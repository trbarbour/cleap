"""The judge of a replay.

It is given the export of a theorem by the source version of Lean (`stock`), the export of the replay
(`target`), and the export of `lean/Realisation.lean` (`real`). It trusts nothing that `lean/Translate.lean`
says and shares no code with it. It checks that

1. each file comes from the pinned version;
2. every constant of the target is the stock one of the same name, equal in every field under the
   interpretation of the README, or is supplied by `Realisation.lean`; and the theorem is among them;
3. the constants that the interpretation replaces have the types it says, and the reviewed bodies;
4. every constant that the theorem reaches, through types and bodies, is declared, and the axioms among them
   are within the budget.

It doesn't check proofs. That is for the kernels to which `verify.py` gives the same target file.

Expressions are compared up to the names and the bracket style of bound variables, which no kernel sees.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, Final

#: An expression, a level or a name is a number: equal numbers mean equal structure, across all files.
Node = int
Shape = tuple[Any, ...]

QUOTIENT: Final = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound")
SWAPS: Final[Mapping[str, str]] = {
    "WellFounded.fixF": "Realisation.fixF",
    "WellFounded.fixGraph_fixF": "Realisation.fixGraph_fixF",
    "WellFounded.fixF_eq": "Realisation.fixF_eq",
}


class Refusal(Exception):
    """Why a replay isn't certified. `kind` is one of a fixed set, so that tests can ask for it."""

    def __init__(self, kind: str, detail: str) -> None:
        super().__init__(f"{kind}: {detail}")
        self.kind = kind
        self.detail = detail


class Terms:
    """All structures seen so far, each once."""

    def __init__(self) -> None:
        self.shapes: list[Shape] = []
        self.index: dict[Shape, Node] = {}
        self.zero = self.make(("zero",))

    def make(self, shape: Shape) -> Node:
        node = self.index.get(shape)
        if node is None:
            node = len(self.shapes)
            self.index[shape] = node
            self.shapes.append(shape)
        return node

    def children(self, node: Node) -> tuple[Node, ...]:
        match self.shapes[node]:
            case ("succ", a) | ("sort", a) | ("proj", _, _, a):
                return (a,)
            case ("const", _, us):
                return tuple(us)
            case ("max" | "imax" | "app" | "lam" | "pi", a, b):
                return (a, b)
            case ("let", a, b, c):
                return (a, b, c)
            case _:
                return ()

    def rebuild(self, node: Node, leaf: Callable[[Shape], Shape | None]) -> Node:
        """`node` with every shape for which `leaf` answers replaced by that answer."""
        memo: dict[Node, Node] = {}
        stack = [node]
        while stack:
            n = stack[-1]
            if n in memo:
                stack.pop()
                continue
            shape = self.shapes[n]
            new = leaf(shape)
            if new is None:
                todo = [c for c in self.children(n) if c not in memo]
                if todo:
                    stack.extend(todo)
                    continue
                match shape:
                    case ("succ" | "sort" as k, a):
                        new = (k, memo[a])
                    case ("proj", s, i, a):
                        new = ("proj", s, i, memo[a])
                    case ("const", c, us):
                        new = ("const", c, tuple(memo[u] for u in us))
                    case ("max" | "imax" | "app" | "lam" | "pi" as k, a, b):
                        new = (k, memo[a], memo[b])
                    case ("let", a, b, c):
                        new = ("let", memo[a], memo[b], memo[c])
                    case _:
                        new = shape
            memo[n] = self.make(new)
            stack.pop()
        return memo[node]

    def instantiate(self, node: Node, levels: Mapping[str, Node]) -> Node:
        """`node` with universe parameters replaced."""

        def leaf(shape: Shape) -> Shape | None:
            if shape[0] == "param" and shape[1] in levels:
                return self.shapes[levels[shape[1]]]
            return None

        return self.rebuild(node, leaf)

    def rename(self, node: Node, names: Mapping[str, str]) -> Node:
        """`node` with constants renamed."""

        def leaf(shape: Shape) -> Shape | None:
            if shape[0] == "const" and shape[1] in names:
                return ("const", names[shape[1]], shape[2])
            return None

        return self.rebuild(node, leaf)

    def mentions(self, nodes: Iterable[Node], seen: set[Node]) -> set[str]:
        """The constants in `nodes`. Nodes in `seen` are passed over, and those visited are added to it."""
        out: set[str] = set()
        stack = list(nodes)
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            match self.shapes[n]:
                case ("const", c, _):
                    out.add(c)
                case ("proj", s, _, a):
                    out.add(s)
                    stack.append(a)
                case ("nat", _):
                    out.add("Nat")
                case ("str", _):
                    out.update(("String", "String.ofList", "Char.ofNat"))
                case ("sort", _):
                    pass
                case _:
                    stack.extend(self.children(n))
        return out


@dataclass(frozen=True)
class Decl:
    """A constant. `data` holds what else belongs to it and isn't an expression."""

    kind: str
    name: str
    params: tuple[str, ...]
    type: Node
    value: Node | None = None
    data: tuple[Any, ...] = ()
    #: A recursor's rules: constructor, number of fields, right-hand side.
    rules: tuple[tuple[str, int, Node], ...] = ()
    #: Constants that belong to this one: a type's constructors, its group.
    kin: tuple[str, ...] = ()

    def nodes(self) -> tuple[Node, ...]:
        own = (self.type,) if self.value is None else (self.type, self.value)
        return own + tuple(r[2] for r in self.rules)


@dataclass
class Export:
    version: str
    githash: str
    decls: dict[str, Decl] = field(default_factory=dict)


#: Reads a constant with its levels as another.
Reading = Callable[[str, tuple[Node, ...]], tuple[str, tuple[Node, ...]]]


def same(name: str, levels: tuple[Node, ...]) -> tuple[str, tuple[Node, ...]]:
    return name, levels


def recursor_arity(path: Path) -> dict[str, int]:
    """How many universe parameters each recursor of an export has."""
    names: dict[int, str] = {0: ""}
    out: dict[str, int] = {}
    with path.open(encoding="utf-8") as file:
        for line in file:
            if line.startswith('{"in"') or line.startswith('{"inductive"'):
                record = json.loads(line)
                if "in" in record:
                    read_name(record, names)
                else:
                    for rec in record["inductive"]["recs"]:
                        out[names[rec["name"]]] = len(rec["levelParams"])
    return out


def component(text: str) -> str:
    """A string component of a name as it is written here. No two names are written alike: a component is quoted
    if it could be read as several, as a number (`#1`), as a quoted one or as nothing."""
    if text and not any(c in ".#«»" for c in text):
        return text
    return "«" + text.replace("»", "»»") + "»"


def read_name(record: Mapping[str, Any], names: dict[int, str]) -> None:
    part = record.get("str") or record["num"]
    text = component(part["str"]) if "str" in part else f"#{part['i']}"
    prefix = names[part["pre"]]
    names[record["in"]] = f"{prefix}.{text}" if prefix else text


def load(path: Path, terms: Terms, reading: Reading = same) -> Export:
    """Reads an export. Constants inside expressions are read by `reading`; declarations keep their names."""
    names: dict[int, str] = {0: ""}
    levels: dict[int, Node] = {0: terms.zero}
    exprs: dict[int, Node] = {}
    export: Export | None = None

    def put(decl: Decl) -> None:
        assert export is not None
        if decl.name in export.decls:
            raise Refusal("twice", decl.name)
        export.decls[decl.name] = decl

    def head(r: Mapping[str, Any]) -> tuple[str, tuple[str, ...], Node]:
        return names[r["name"]], tuple(names[p] for p in r["levelParams"]), exprs[r["type"]]

    def group(r: Mapping[str, Any]) -> tuple[str, ...]:
        return tuple(names[n] for n in r["all"])

    with path.open(encoding="utf-8") as file:
        for line in file:
            r = json.loads(line)
            if "in" in r:
                read_name(r, names)
            elif "il" in r:
                match r:
                    case {"succ": a}:
                        shape: Shape = ("succ", levels[a])
                    case {"max": [a, b]}:
                        shape = ("max", levels[a], levels[b])
                    case {"imax": [a, b]}:
                        shape = ("imax", levels[a], levels[b])
                    case {"param": n}:
                        shape = ("param", names[n])
                    case _:
                        raise Refusal("format", line[:200])
                levels[r["il"]] = terms.make(shape)
            elif "ie" in r:
                match r:
                    case {"bvar": i}:
                        shape = ("bvar", i)
                    case {"sort": u}:
                        shape = ("sort", levels[u])
                    case {"const": {"name": n, "us": us}}:
                        c, ls = reading(names[n], tuple(levels[u] for u in us))
                        shape = ("const", c, ls)
                    case {"app": {"fn": f, "arg": a}}:
                        shape = ("app", exprs[f], exprs[a])
                    case {"lam": {"type": t, "body": b}}:
                        shape = ("lam", exprs[t], exprs[b])
                    case {"forallE": {"type": t, "body": b}}:
                        shape = ("pi", exprs[t], exprs[b])
                    case {"letE": {"type": t, "value": v, "body": b}}:
                        shape = ("let", exprs[t], exprs[v], exprs[b])
                    case {"proj": {"typeName": s, "idx": i, "struct": e}}:
                        shape = ("proj", names[s], i, exprs[e])
                    case {"natVal": v}:
                        shape = ("nat", v)
                    case {"strVal": v}:
                        shape = ("str", v)
                    case _:
                        raise Refusal("format", line[:200])
                exprs[r["ie"]] = terms.make(shape)
            elif "meta" in r:
                lean = r["meta"]["lean"]
                export = Export(lean["version"], lean["githash"])
            elif "axiom" in r:
                a = r["axiom"]
                put(Decl("axiom", *head(a), data=(a["isUnsafe"],)))
            elif "def" in r:
                d = r["def"]
                put(Decl("def", *head(d), exprs[d["value"]], (d["safety"], group(d))))
            elif "thm" in r:
                t = r["thm"]
                put(Decl("thm", *head(t), exprs[t["value"]], (group(t),)))
            elif "opaque" in r:
                o = r["opaque"]
                put(Decl("opaque", *head(o), exprs[o["value"]], (o["isUnsafe"], group(o))))
            elif "quot" in r:
                q = r["quot"]
                put(Decl("quot", *head(q), data=(q["kind"],)))
            elif "inductive" in r:
                block = r["inductive"]
                for t in block["types"]:
                    ctors = tuple(names[c] for c in t["ctors"])
                    data: tuple[Any, ...] = (t["numParams"], t["numIndices"], t["numNested"], t["isRec"], t["isUnsafe"])
                    put(Decl("type", *head(t), data=data, kin=ctors + group(t)))
                for c in block["ctors"]:
                    data = (c["cidx"], c["numParams"], c["numFields"], c["isUnsafe"])
                    put(Decl("ctor", *head(c), data=data, kin=(names[c["induct"]],)))
                for e in block["recs"]:
                    rules = tuple((names[u["ctor"]], u["nfields"], exprs[u["rhs"]]) for u in e["rules"])
                    data = tuple(e[k] for k in ("numParams", "numIndices", "numMotives", "numMinors", "k"))
                    put(Decl("rec", *head(e), data=data, rules=rules, kin=group(e)))
            else:
                raise Refusal("format", line[:200])
    if export is None:
        raise Refusal("format", f"{path.name} has no header")
    return export


def aligned(terms: Terms, d: Decl, params: tuple[str, ...], first: Node | None = None) -> Decl:
    """`d` with its universe parameters named `params`. If `first` is given, it replaces the first one."""
    own = d.params if first is None else d.params[1:]
    if len(own) != len(params):
        raise Refusal("interpretation", f"{d.name} has {len(own)} universe parameters, not {len(params)}")
    levels = {p: terms.make(("param", q)) for p, q in zip(own, params, strict=True)}
    if first is not None:
        levels[d.params[0]] = first

    def inst(n: Node) -> Node:
        return terms.instantiate(n, levels)

    return Decl(d.kind, d.name, params, inst(d.type), None if d.value is None else inst(d.value), d.data,
                tuple((c, k, inst(e)) for c, k, e in d.rules), d.kin)


def difference(a: Decl, b: Decl) -> str | None:
    """The first field in which two constants differ."""
    for what, x, y in (("kind", a.kind, b.kind), ("universe parameters", a.params, b.params),
                       ("statement", a.type, b.type), ("body", a.value, b.value), ("rules", a.rules, b.rules),
                       ("data", a.data, b.data), ("group", a.kin, b.kin)):
        if x != y:
            return what
    return None


def proves(terms: Terms, rec: Decl) -> bool:
    """Whether every motive of a recursor is a predicate."""
    params, motives = rec.data[0], rec.data[2]
    node = rec.type
    for i in range(params + motives):
        _, domain, node = terms.shapes[node]
        if i >= params:
            while terms.shapes[domain][0] == "pi":
                domain = terms.shapes[domain][2]
            if terms.shapes[domain] != ("sort", terms.zero):
                return False
    return True


def reach(uses: Callable[[str], Iterable[str]], root: str) -> dict[str, str]:
    """Everything reached from `root`, each with where it was reached from."""
    came: dict[str, str] = {root: root}
    queue = [root]
    for n in queue:
        for m in uses(n):
            if m not in came:
                came[m] = n
                queue.append(m)
    return came


def path_to(came: Mapping[str, str], n: str) -> list[str]:
    out = [n]
    while came[n] != n:
        n = came[n]
        out.append(n)
    return out[::-1]


@dataclass(frozen=True)
class Walk:
    """The constants a theorem depends on, through types and bodies."""

    axioms: tuple[str, ...]
    came: Mapping[str, str]

    def path(self, n: str) -> list[str]:
        return path_to(self.came, n)


def walk(terms: Terms, export: Export, root: str) -> Walk:
    decls = export.decls

    def uses(n: str) -> list[str]:
        d = decls.get(n)
        if d is None:
            raise Refusal("missing", n)
        return sorted(terms.mentions(d.nodes(), set()) | set(d.kin))

    came = reach(uses, root)
    return Walk(tuple(sorted(n for n in came if decls[n].kind == "axiom")), came)


def statement_uses(terms: Terms, export: Export) -> Callable[[str], Iterable[str]]:
    """What the meaning of a constant depends on: not on the proofs of the theorems that it mentions."""

    def uses(n: str) -> list[str]:
        d = export.decls[n]
        nodes = (d.type,) if d.kind == "thm" else d.nodes()
        return sorted(terms.mentions(nodes, set()) | set(d.kin))

    return uses


@dataclass(frozen=True)
class Verdict:
    stock: Walk
    target: Walk
    #: The replaced constants that the meaning of the statement reaches. If there are none, the statement
    #: means on the target what it says, with no interpretation at all.
    read_over: tuple[str, ...]
    declarations: int


@dataclass(frozen=True)
class Pin:
    version: str
    githash: str


def judge(stock_file: Path, target_file: Path, real_file: Path, root: str, budget: frozenset[str],
          source: Pin, target_pin: Pin) -> Verdict:
    """The verdict on a replay, or `Refusal`."""
    terms = Terms()
    real = load(real_file, terms)
    target = load(target_file, terms)
    raw = load(stock_file, terms)
    for export, pin, what in ((raw, source, "source"), (target, target_pin, "target"), (real, target_pin, "target")):
        if Pin(export.version, export.githash) != pin:
            raise Refusal("pin", f"{what}: Lean {export.version} {export.githash}, not {pin.version} {pin.githash}")
    if root not in raw.decls:
        raise Refusal("missing", f"{root} in the stock export")

    # The table of the interpretation, from the two versions' own recursors and quotients.
    old, new = recursor_arity(stock_file), recursor_arity(target_file)
    widened = {r for r in old if r in new and new[r] == old[r] + 1}
    narrowed = {r for r in old if r in new and new[r] + 1 == old[r]}
    old_quot, new_quot = raw.decls.get("Quot"), real.decls.get("Quot")
    if new_quot is None:
        raise Refusal("missing", "Quot in the export of Realisation.lean")
    boxed = QUOTIENT if old_quot is not None and old_quot.type != new_quot.type else ()
    moved = {n: f"Realisation.{n}" for n in (*boxed, *narrowed)}

    def reading(name: str, levels: tuple[Node, ...]) -> tuple[str, tuple[Node, ...]]:
        if name in widened:
            return name, (terms.zero, *levels)
        return moved.get(name, name), levels

    stock = load(stock_file, terms, reading)
    unread = {real_name: stock_name for stock_name, real_name in SWAPS.items()}

    # Every constant of the target is the stock one, as the interpretation has it, or is supplied.
    origin = {there: here for here, there in moved.items()}
    for name, t in target.decls.items():
        here = origin.get(name)
        if here in narrowed:
            d = stock.decls[here]
            if t.kind != "def" or t.params != d.params or t.type != d.type:
                raise Refusal("interpretation", f"{name} isn't a definition of the type of {here}")
        elif name.startswith("Realisation.") or name in boxed:
            r = real.decls.get(name)
            if r is None:
                raise Refusal("foreign", name)
            if (why := difference(t, r)) is not None:
                raise Refusal("realisation", f"{name}: another {why} than in Realisation.lean")
            if here is not None and here in stock.decls:
                d = stock.decls[here]
                if aligned(terms, t, d.params).type != d.type:
                    raise Refusal("interpretation", f"{name} hasn't the type of {here}")
        elif name not in stock.decls:
            raise Refusal("foreign", name)
        elif name in SWAPS:
            d = stock.decls[name]
            r = aligned(terms, real.decls[SWAPS[name]], d.params)
            assert r.value is not None
            if t.type != d.type or terms.rename(r.type, unread) != d.type or t.params != d.params:
                raise Refusal("altered", f"{name}: another statement")
            if t.kind != d.kind or t.value != terms.rename(r.value, unread):
                raise Refusal("realisation", f"{name}: the body isn't the one in Realisation.lean")
        else:
            d, at_prop = stock.decls[name], ""
            if name in widened:
                t, at_prop = aligned(terms, t, d.params, terms.zero), " at Prop"
            elif name in narrowed:
                d, at_prop = aligned(terms, raw.decls[name], t.params, terms.zero), " at Prop"
            # Lean 4.38 gives a recursor into propositions no computation rules. They would relate proofs of
            # one proposition, which are equal anyway.
            if d.kind == "rec" and (name in narrowed or not d.rules and proves(terms, d)):
                d, t = replace(d, rules=()), replace(t, rules=())
            if (why := difference(t, d)) is not None:
                raise Refusal("altered", f"{name}{at_prop}: another {why}")
    if root not in target.decls:
        raise Refusal("missing", f"{root} in the target")

    before, after = walk(terms, raw, root), walk(terms, target, root)
    if extra := sorted(set(after.axioms) - budget):
        raise Refusal("budget", f"{extra[0]}: {' > '.join(after.path(extra[0]))}")

    changed = set(SWAPS) | set(moved.values())
    return Verdict(before, after, tuple(sorted(changed & set(reach(statement_uses(terms, target), root)))), len(target.decls))


def judge_same_kernel(stock_file: Path, target_file: Path, root: str, budget: frozenset[str], pin: Pin,
                      swap: tuple[str, str]) -> Verdict:
    """The verdict on a replay in the source's own kernel, where nothing needs interpreting. The target is the
    stock export with the body of `swap[0]` replaced by that of `swap[1]`, which has the same type."""
    terms = Terms()
    stock, target = load(stock_file, terms), load(target_file, terms)
    for export in (stock, target):
        if Pin(export.version, export.githash) != pin:
            raise Refusal("pin", f"Lean {export.version} {export.githash}, not {pin.version} {pin.githash}")
    old, new = swap
    came = walk(terms, target, root).came
    for name in came:
        t, d = target.decls[name], stock.decls.get(name)
        if d is None:
            # What only the new body needs. The kernel checks it, and its axioms are counted with the rest.
            continue
        if name == old:
            r = aligned(terms, target.decls[new], d.params)
            if r.type != d.type:
                raise Refusal("interpretation", f"{new} hasn't the type of {old}")
            d = replace(d, value=r.value)
        if (why := difference(t, d)) is not None:
            raise Refusal("altered", f"{name}: another {why}")
    before, after = walk(terms, stock, root), walk(terms, target, root)
    if extra := sorted(set(after.axioms) - budget):
        raise Refusal("budget", f"{extra[0]}: {' > '.join(after.path(extra[0]))}")
    return Verdict(before, after, (old,) if old in reach(statement_uses(terms, target), root) else (), len(came))
