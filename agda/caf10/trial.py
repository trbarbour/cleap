#!/usr/bin/env python3
"""How far the audit's result depends on the order in which its roots are imported (step CAF10, doc/reports/REPORT-CAF10.md).

    trial.py kinds              small studies, made here: each way to use a builtin without naming it, in a definition that Agda
                                keeps and in two that it drops, after and before a module that imports the builtin. And what
                                each of three checks sees. Two minutes
    trial.py orders             all orders of small sets of roots, against a model of Agda. Two minutes
    trial.py whole DIR          the present study: all roots together, then each module by itself with nothing loaded but what it
                                imports, and the three checks. It fills DIR, which must not exist. Half an hour
    trial.py sample DIR N       N roots of the present study, each by itself from nothing, against the interfaces in DIR

With --agda v290 before the command, Agda 2.9.0 takes the place of the study's pin: a rehearsal of a change of the pin (step
CAF11, doc/reports/REPORT-CAF11.md). The programs are then built against it.

Exit codes: 0 as expected, 1 not. It needs Nix, and works on copies.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Iterator, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from queue import Empty, SimpleQueue
from typing import Final

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
sys.path.insert(0, str(AGDA / "caf3"))
sys.dont_write_bytecode = True

import gate                             # noqa: E402

type Module = str
type Order = tuple[Module, ...]

PRAGMA: Final = "{-# OPTIONS --safe --cubical-compatible #-}\n"
TOP: Final = "CLeaPAuditedRoots"        # the module over the roots, named as the collector of CAF3 names it
# Agda loads these before any other module, so no import says that a module uses them.
ALWAYS: Final = frozenset({"Agda.Primitive", "Agda.Primitive.Cubical"})
WORKERS: Final = os.cpu_count() or 1


@dataclass(frozen=True)
class Tools:
    agda: str
    reader: str
    collect: str
    kept: str
    prim: Path


def tools(name: str) -> Tools:
    def of(shell: Path, command: str, *args: str) -> list[str]:
        return subprocess.run(["nix-shell", "--pure", str(shell), *args, "--run", command], capture_output=True, text=True, check=True).stdout.split()
    pilot, compilers, collect = of(AGDA / "caf3/toolchain.nix", 'echo "$PILOT" "$COMPILERS"; type -p collect')
    [agda, reader, kept] = of(HERE / "toolchain.nix", 'echo "$PILOT" "$READER"; type -p kept', "--argstr", "name", name)
    assert name != "pin" or agda == pilot and Path(reader).resolve() == Path(f"{compilers}/pin/reader").resolve(), "the two toolchains have different compilers"
    prim = subprocess.run([agda, "--print-agda-data-dir"], capture_output=True, text=True, check=True).stdout.strip()
    return Tools(agda, reader, collect, kept, Path(prim) / "lib/prim")


# What the interfaces keep, and what the two checks that only read them say.

@dataclass
class Kept:
    imports: set[Module] = field(default_factory=set)
    binds: set[str] = field(default_factory=set)
    keeps: set[str] = field(default_factory=set)
    mentions: set[Module] = field(default_factory=set)
    writes: set[str] = field(default_factory=set)       # the builtins that its tokens ask for


def interfaces(tree: Path) -> dict[str, Path]:
    """Agda's interfaces below a copy of the study, by their path in it, but for the module over the roots."""
    return {p.relative_to(tree).as_posix(): p for p in tree.rglob("*.agdai") if p.stem != TOP}


def kept(t: Tools, tree: Path) -> dict[Module, Kept]:
    files = [*map(str, interfaces(tree).values()), *map(str, t.prim.rglob("*.agdai"))]
    out = subprocess.run([t.kept, *(str(tree / s) for s in ("src", "clients", "clients/main", "test/refused")), str(t.prim)], input="".join(f + "\n" for f in files),
                         env=os.environ | {"LANG": "C.UTF-8"}, capture_output=True, text=True, check=True).stdout.splitlines()
    assert out[-1] == f"end\t{len(files)}", out[-1]
    found: dict[Module, Kept] = {}
    for line in out[:-1]:
        m, what, value = line.split("\t")
        k = found.setdefault(m, Kept())
        match what:
            case "import": k.imports.add(value)
            case "binds": k.binds.add(value)
            case "keeps": k.keeps.add(value)
            case "mentions": k.mentions.add(value)
            case "writes": k.writes.add(value.split(" ")[1])
            case _: raise AssertionError(line)
    return found


def reach(k: Mapping[Module, Kept], m: Module) -> set[Module]:
    seen: set[Module] = set()
    todo = [m]
    while todo:
        if (x := todo.pop()) not in seen:
            seen.add(x)
            todo += k[x].imports if x in k else ()      # a library's modules aren't read
    return seen


def by_names(k: Mapping[Module, Kept], m: Module) -> set[str]:
    """Modules whose names a kept definition mentions, and that no import reaches."""
    return k[m].mentions - reach(k, m) - ALWAYS


def by_tokens(k: Mapping[Module, Kept], m: Module) -> set[str]:
    """Builtins that a token of the source asks for, and that no module binds which an import reaches."""
    return k[m].writes - {b for x in reach(k, m) | ALWAYS if x in k for b in k[x].binds}


# Runs of Agda.

@dataclass(frozen=True)
class Run:
    error: str                          # Agda's name for its error; nothing if it accepted
    checked: tuple[Module, ...]         # the modules that it checked instead of loading them, in this order
    seconds: float
    alone: Mapping[Module, float]       # for each of those, the time without that of the modules it had to check first


def run(t: Tools, tree: Path, home: Path, roots: Sequence[Module]) -> Run:
    """Agda on a module that imports the roots in this order, which is how the collector of CAF3 runs it."""
    (tree / f"src/{TOP}.agda").write_text(f"{PRAGMA}module {TOP} where\n" + "".join(f"import {m}\n" for m in roots), encoding="utf-8")
    home.mkdir(exist_ok=True)
    start = time.monotonic()
    p = subprocess.Popen([t.agda, "--trace-imports=3", f"src/{TOP}.agda"], cwd=tree, env={"HOME": str(home), "LANG": "C.UTF-8", "PATH": os.environ["PATH"]},
                         stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    assert p.stdout is not None
    checked: list[Module] = []
    own: dict[Module, float] = {}
    open_: list[Module] = []
    text: list[str] = []
    last = start
    for line in p.stdout:
        now = time.monotonic()
        if open_:
            own[open_[-1]] += now - last
        last = now
        text.append(line)
        if found := re.match(r"\s*Checking (\S+) \(", line):
            checked.append(found[1])
            own[found[1]] = 0
            open_.append(found[1])
        elif (found := re.match(r"\s*Finished (\S+?)\.?$", line)) and open_ and found[1] == open_[-1]:
            open_.pop()
    code, all_ = p.wait(), "".join(text)
    found = re.search(r"error: (\[\w+\])", all_)
    return Run("" if code == 0 else found[1] if found else all_[-300:], tuple(checked), time.monotonic() - start, own)


def by_itself(t: Tools, tree: Path, home: Path, interface: str, m: Module) -> str:
    """Check one module again, with the ready interfaces of all others in the tree. Agda loads only those that it imports, so
    nothing else is there to help it. The answer is nothing if the new interface is the old one, byte for byte."""
    file = tree / interface
    old = file.read_bytes()
    file.unlink()
    r = run(t, tree, home, [m])
    new = file.read_bytes() if file.exists() else b""
    file.write_bytes(old)
    if r.error:
        return r.error
    if set(r.checked) != {TOP, m}:
        return f"no verdict: Agda checked {' '.join(r.checked)}"
    return "" if new == old else "another interface"


# Small studies.

@dataclass(frozen=True)
class Source:
    text: str
    imports: Order = ()
    binds: bool = False         # it brings the builtin
    needs: bool = False         # it uses the builtin and doesn't import it


def study(tree: Path, modules: Mapping[Module, Source]) -> None:
    for path in ("cleap-agda.agda-lib", "clients/clients.agda-lib"):
        (tree / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(AGDA / path, tree / path)
    for d in ("src", "clients/main", "test/refused"):
        (tree / d).mkdir(parents=True)
    for m, s in modules.items():
        (tree / f"src/{m}.agda").write_text(f"{PRAGMA}module {m} where\n" + "".join(f"import {i}\n" for i in s.imports) + s.text, encoding="utf-8")


def collected(t: Tools, tree: Path, scratch: Path, roots: Sequence[Module]) -> tuple[str, gate.Evidence | None]:
    """The present collector: Agda's error, or the evidence. Its copy of the study stays below `scratch`."""
    paths = [f"src/{m}.agda" for m in roots]
    r = subprocess.run([t.collect, t.agda, t.reader, str(tree), str(scratch), *paths], env=os.environ | {"LANG": "C.UTF-8"}, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if r.returncode:
        found = re.search(r"error: (\[\w+\])", r.stderr)
        return found[1] if found else r.stderr.strip()[-300:], None
    return "", gate.read_evidence(0, r.stdout, r.stderr, paths)


@dataclass(frozen=True)
class Kind:
    name: str
    definition: str             # of X, which borrows
    helper: str                 # Agda's module that binds the builtin
    phrase: str                 # what the audit calls it
    builtin: str                # the builtin, by Agda's name
    named: bool = False         # it can't do without the name


BOX: Final = "data One : Set where\n  one : One\ndata Box {A : Set} (x : A) : Set where\n  box : Box x\n"
KINDS: Final = (
    Kind("a number", "X = box {x = 3}", "Agda.Builtin.Nat", "a number", "NATURAL"),
    Kind("a decimal number", "X = box {x = 1.5}", "Agda.Builtin.Float", "a decimal number", "FLOAT"),
    Kind("a character", "X = box {x = 'c'}", "Agda.Builtin.Char", "a character", "CHAR"),
    Kind("a text", 'X = box {x = "t"}', "Agda.Builtin.String", "a text", "STRING"),
    Kind("quote", "X = box {x = quote Box}", "Agda.Builtin.Reflection", "`quote`", "QNAME"),
    Kind("quoteTerm", "X = box {x = quoteTerm Set}", "Agda.Builtin.Reflection", "`quoteTerm`", "AGDATERM"),
    Kind("with … in", "X : One → One\nX x with x in e\n... | one = one", "Agda.Builtin.Equality", "`with … in`", "EQUALITY", named=True),
)
PLACES: Final = ("public", "private, unused", "without a name")


def placed(k: Kind, place: str) -> str:
    match place:
        case "public": return k.definition.replace("X", "b") + "\n"
        case "private, unused": return "private\n" + "".join(f"  {l}\n" for l in k.definition.replace("X", "b").splitlines())
        case _: return k.definition.replace("X", "_") + "\n"


@dataclass(frozen=True)
class Control:
    """A borrower, or a correct module, that is easy to misjudge."""
    name: str
    helper: str                 # Agda's module that H imports
    text: str                   # of B
    imports: str                # what B imports, by the evidence
    finding: str = ""           # what the audit says of B, if B borrows


STEPS: Final = "data One : Set where\n  one : One\n_>>=_ : One → (One → One) → One\none >>= f = f one\n"
DO: Final = "private\n  f : One → One\n  f x with (do\n    let y = x\n    z ← y\n    z) in e\n  ... | one = one\n"
CONTROLS: Final = (
    Control("a let without in, in a do within a with … in", "Agda.Builtin.Equality", STEPS + DO, "Agda.Primitive", "writes `with … in` in line 12, and nothing that it imports binds the builtin EQUALITY"),
    Control("the same, with the import", "Agda.Builtin.Equality", "import Agda.Builtin.Equality\n" + STEPS + DO, "Agda.Builtin.Equality Agda.Primitive"),
    Control("with without in, and later a do that has a let with in and one without", "Agda.Builtin.Equality",
            STEPS + "f : One → One\nf x with x\n... | one = do\n  let y = one\n  z ← let w = y in w\n  (let v = z in v)\n", "Agda.Primitive"),
    Control("a let with in, within a with without in", "Agda.Builtin.Equality", STEPS + "f : One → One\nf x with (let y = x in ((y)))\n... | one = one\n", "Agda.Primitive"),
    Control("comments, names, the number of a fixity, and the text of a warning", "Agda.Builtin.Nat",
            BOX + "-- 3 'c' \"t\" quote\n{- with x in 1.5 -}\nx3 : One → One → One\nx3 one one = one\ninfixl 6 _+1_\n_+1_ : One → One → One\n_+1_ = x3\n{-# WARNING_ON_USAGE x3 \"it has 1 value\" #-}\n", "Agda.Primitive"),
    Control("a number of a type of its own, by FromNat", "Agda.Builtin.FromNat",
            "open import Agda.Builtin.FromNat\nopen import Agda.Builtin.Unit\ndata One : Set where\n  one : One\ninstance\n  n : Number One\n  n = record { Constraint = λ _ → ⊤ ; fromNat = λ _ → one }\nx : One\nx = 3\n", "Agda.Builtin.FromNat Agda.Builtin.Unit Agda.Primitive"),
    Control("a plain number, beside a module that brings FromNat", "Agda.Builtin.FromNat", f"open import Agda.Builtin.Nat\n{BOX}private\n  b = box {{x = 3}}\nx : Nat\nx = 3\n", "Agda.Builtin.Nat Agda.Primitive"),
)


@dataclass(frozen=True)
class Seen:
    helped: str         # Agda's error if the helper comes first
    bare: str           # if it comes last
    evidence: str       # what the collector's evidence says about the borrower
    names: bool
    tokens: bool
    itself: bool        # refused if it is checked by itself


def borrow(t: Tools, d: Path, text: str, helper: str) -> Seen:
    tree = d / "study"
    study(tree, {"H": Source(f"import {helper}\n"), "B": Source(text)})
    error, e = collected(t, tree, d / "after", ["H", "B"])
    turned, _ = collected(t, tree, d / "before", ["B", "H"])
    if e is None:
        return Seen(error, turned, "", False, False, False)
    k = kept(t, d / "after/study")
    [interface] = [p for p in interfaces(d / "after/study") if p.endswith("/B.agdai")]
    said = "; ".join([f"imports {' '.join(sorted(e.imports['B'])) or 'nothing'}", *(b for m, b in sorted(e.breaches) if m == "B")])
    return Seen(error, turned, said, bool(by_names(k, "B")), bool(by_tokens(k, "B")), bool(by_itself(t, d / "after/study", d / "home", interface, "B")))


NOTHING: Final = "[NoBindingForBuiltin]"


def kinds(t: Tools) -> int:
    jobs = [(f"{k.name}, {place}", placed(k, place), k, place == "public", borrows) for k in KINDS for place in PLACES if not (k.named and place == "without a name") for borrows in (True, False)]
    good = 0
    with tempfile.TemporaryDirectory(prefix="caf10-") as tmp, ThreadPoolExecutor(WORKERS) as pool:
        def one(x: tuple[int, tuple[str, str, Kind, bool, bool]]) -> tuple[bool, str]:
            n, (name, text, k, stays, borrows) = x
            s = borrow(t, Path(tmp) / str(n), BOX + text if borrows else f"import {k.helper}\n{BOX}{text}", k.helper)
            plain = "imports Agda.Primitive" if borrows else f"imports {' '.join(sorted(['Agda.Primitive', k.helper]))}"
            if borrows:         # what the audit finds since it has both checks (REPORT-CAF10.md, P1)
                line = 3 + (BOX + text[:text.index("with" if k.named else "{x =")]).count("\n")
                plain += f"; uses {k.helper} and doesn't import it" if stays else ""
                plain += f"; writes {k.phrase} in line {line}, and nothing that it imports binds the builtin {k.builtin}"
            wanted = Seen("", NOTHING if borrows else "", plain, borrows and stays, borrows, borrows)
            return s == wanted, row(name + ("" if borrows else ", with the import"), s) + ("" if s == wanted else f"\n        expected {wanted}")
        for ok, text in pool.map(one, enumerate(jobs)):
            good += ok
            print(("ok      " if ok else "FAILED  ") + text, flush=True)
        def control(x: tuple[int, Control]) -> tuple[bool, str]:
            n, c = x
            s = borrow(t, Path(tmp) / f"control{n}", c.text, c.helper)
            borrows = bool(c.finding)
            wanted = Seen("", NOTHING if borrows else "", f"imports {c.imports}" + (f"; {c.finding}" if borrows else ""), False, borrows, borrows)
            return s == wanted, row(c.name, s) + ("" if s == wanted else f"\n        expected {wanted}")
        for ok, text in pool.map(control, enumerate(CONTROLS)):
            good += ok
            print(("ok      " if ok else "FAILED  ") + text, flush=True)
    total = len(jobs) + len(CONTROLS)
    print(f"{good} of {total} as expected")
    return 0 if good == total else 1


def row(name: str, s: Seen) -> str:
    found = ", ".join(n for n, b in (("names", s.names), ("tokens", s.tokens), ("by itself", s.itself)) if b)
    return f"{name}: after {s.helped or 'passes'}, before {s.bare or 'passes'}; evidence: {s.evidence}; seen by: {found or 'none'}"


# All orders of a few roots.

@dataclass(frozen=True)
class Small:
    name: str
    modules: Mapping[Module, Source]
    roots: Order


def model(modules: Mapping[Module, Source], order: Order) -> bool:
    """Agda checks a module when it is first needed, after all its imports in their order, and with every builtin that anything
    checked before has brought. So an order fails exactly if a module that needs the builtin comes before all that bring it."""
    seen: set[Module] = set()
    there = False

    def visit(m: Module) -> bool:
        nonlocal there
        if m in seen:
            return True
        seen.add(m)
        if m not in modules:            # Agda's own, which borrow nothing
            return True
        s = modules[m]
        if not all([visit(i) for i in s.imports]) or s.needs and not there:
            return False
        there |= s.binds
        return True
    return all(visit(m) for m in order)


NAT: Final = "open import Agda.Builtin.Nat\n"
BORROWS: Final = Source(BOX + "b = box {x = 3}\n", needs=True)
HIDDEN: Final = Source(BOX + "private\n  b = box {x = 3}\n", needs=True)
# All of Agda's own modules that --safe --cubical-compatible may import. Each brings its builtins.
EVERYTHING: Final = tuple("Agda.Builtin." + m for m in (
    "Bool Char Char.Properties Equality Float Float.Properties FromNat FromNeg FromString Int List Maybe Nat Reflection Reflection.Properties "
    "Sigma Strict String String.Properties Unit Word Word.Properties").split())
PLAIN: Final = """data Nat : Set where
  zero : Nat
  suc : Nat → Nat
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open Pair public
map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
swap : ∀ {A B : Set} → Pair A B → Pair B A
swap p .fst = snd p
swap p .snd = fst p
half : Nat → Nat
half (suc (suc n)) with half n
... | m = suc m
half _ = zero
"""
NUMBERS: Final = NAT + """open import Agda.Builtin.Equality
f : Nat → Nat
f 0 = 3
f (suc n) = n * 2
p : f 5 ≡ 8
p = refl
g : (n m : Nat) → n ≡ m → m ≡ n
g n m e rewrite e = refl
"""
SETS: Final = (
    Small("one that binds, one that borrows, a private one that borrows, one with the import, one without a number", {
        "N": Source(NAT + "n : Nat\nn = 1\n", binds=True), "B": BORROWS, "P": HIDDEN, "E": Source(NAT + BORROWS.text, binds=True), "T": Source(BOX + "b = box {x = one}\n")}, ("N", "B", "P", "E", "T")),
    Small("the borrower is shared, and only one of its users helps it", {
        "N": Source(NAT, binds=True), "L": BORROWS, "A": Source("", ("N", "L")), "B": Source("", ("L",)), "T": Source(BOX)}, ("A", "B", "L", "T")),
    Small("the helpful user names its imports the other way round", {
        "N": Source(NAT, binds=True), "L": BORROWS, "A": Source("", ("L", "N")), "B": Source("", ("L",)), "T": Source(BOX)}, ("A", "B", "N", "T")),
    Small("nobody borrows", {"N": Source(NAT, binds=True), "E": Source(NAT + BORROWS.text, binds=True), "T": Source(BOX), "U": Source("", ("T", "E"))}, ("N", "E", "T", "U")),
    Small("one brings all builtins, the others borrow nothing", {"A": Source("", EVERYTHING, binds=True), "D": Source(PLAIN), "M": Source(NUMBERS, binds=True), "U": Source("import D\nimport M\n", binds=True)}, ("A", "D", "M", "U")),
)


def orders(t: Tools) -> int:
    bad = 0
    with tempfile.TemporaryDirectory(prefix="caf10-") as tmp, ThreadPoolExecutor(WORKERS) as pool:
        for n, s in enumerate(SETS):
            tree = Path(tmp) / f"{n}"
            study(tree, s.modules)

            def one(x: tuple[int, Order]) -> tuple[Order, str, tuple[object, ...] | None, dict[str, bytes]]:
                scratch = Path(tmp) / f"{n}-{x[0]}"
                error, e = collected(t, tree, scratch, x[1])
                made = {} if e is None else {p.rsplit("/", 1)[1]: f.read_bytes() for p, f in interfaces(scratch / "study").items()}
                shutil.rmtree(scratch)
                return x[1], error, None if e is None else (e.projects, e.imports, e.builtins, e.breaches), made
            got = list(pool.map(one, enumerate(itertools.permutations(s.roots))))
            passed = [g for g in got if not g[1]]
            wrong = [o for o, error, _, _ in got if (error == "") != model(s.modules, o) or error not in ("", NOTHING)]
            evidence = sum(g[2] != passed[0][2] for g in passed)
            differ = sum(g[3] != passed[0][3] for g in passed)
            lone = {m: collected(t, tree, Path(tmp) / f"{n}-{m}", [m])[0] or "passes" for m in s.modules}
            alone = [m for m, r in lone.items() if (r == "passes") != model(s.modules, (m,))]
            ok = not wrong and not evidence and not differ and not alone
            bad += not ok
            print(f"{'ok      ' if ok else 'FAILED  '}{s.name}: {len(passed)} of {len(got)} orders pass, {len(got) - len(wrong)} as the model says\n"
                  f"          other evidence in {evidence} of those that pass, other interfaces in {differ}\n"
                  f"          by themselves: {', '.join(f'{m} {r}' for m, r in lone.items())}", *([f"          against the model: {wrong} {alone}"] if wrong or alone else []), sep="\n", flush=True)
    return 1 if bad else 0


# The present study.

def roots_of(agda: Path) -> list[str]:
    inventory, twice = gate.read_inventory(gate.tsv_files(agda / gate.INVENTORY))
    assert not twice, twice
    return sorted(e.path for e in inventory.values() if e.kind in gate.ROOTS)


def named(path: str) -> Module:
    """The module of a source or of an interface, from its path below the study."""
    return re.sub(r"^(clients/)?(_build/[^/]+/agda/)?(src/|clients/)?|\.agdai?$", "", path).replace("/", ".")


def unpack(tree: Path) -> None:
    packed = subprocess.run(["git", "archive", "HEAD:agda", "src", "clients", "test", "cleap-agda.agda-lib"], cwd=AGDA.parent, capture_output=True, check=True).stdout
    tree.mkdir(parents=True)
    subprocess.run(["tar", "x", "-C", str(tree)], input=packed, check=True)


def taken[T](todo: SimpleQueue[T]) -> Iterator[T]:
    """What this worker gets of a queue that nobody adds to any more. Another may take the last one at any moment."""
    while True:
        try:
            yield todo.get_nowait()
        except Empty:
            return


def whole(t: Tools, d: Path) -> int:
    d.mkdir(parents=True)
    unpack(d / "joint")
    r = run(t, d / "joint", d / "home", [named(p) for p in roots_of(AGDA)])
    print(f"together: {len(roots_of(AGDA))} roots, {len(r.checked) - 1} modules checked, {r.error or 'passes'}, {r.seconds:.0f} s", flush=True)
    if r.error:
        return 1
    (d / "joint.json").write_text(json.dumps({"seconds": r.seconds, "alone": r.alone}))
    files = interfaces(d / "joint")
    modules = {named(p): p for p in files}
    assert modules.keys() == set(r.checked) - {TOP}, sorted(modules.keys() ^ set(r.checked))[:5]
    start = time.monotonic()
    k = kept(t, d / "joint")
    names, tokens = ({m: x for m in modules if (x := check(k, m))} for check in (by_names, by_tokens))
    print(f"read in {time.monotonic() - start:.0f} s: {sum(bool(k[m].writes) for m in modules)} modules write a token that asks for a builtin; borrowed by names {names or 'none'}, by tokens {tokens or 'none'}", flush=True)
    # The longest first, so that no worker is left with one at the end.
    todo: SimpleQueue[Module] = SimpleQueue()
    for m in sorted(modules, key=lambda m: -r.alone[m]):
        todo.put(m)
    found: dict[Module, str] = {}
    took: dict[Module, float] = {}
    lock = threading.Lock()

    def work(n: int) -> None:
        tree = d / f"tree{n}"
        shutil.copytree(d / "joint", tree)
        for m in taken(todo):
            begin = time.monotonic()
            said = by_itself(t, tree, d / f"home{n}", modules[m], m)
            with lock:
                took[m] = time.monotonic() - begin
                if said:
                    found[m] = said
        shutil.rmtree(tree)
    start = time.monotonic()
    with ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(work, range(WORKERS)))
    print(f"each by itself: {len(took)} modules, {len(took) - len(found)} with the same interface, byte for byte; {time.monotonic() - start:.0f} s on {WORKERS} cores, {sum(took.values()):.0f} s of runs, median {statistics.median(took.values()):.1f} s")
    for m, said in sorted(found.items()):
        print(f"  {m}: {said}")
    return 1 if found or names or tokens or len(took) != len(modules) else 0


def sample(t: Tools, d: Path, count: int) -> int:
    joint = json.loads((d / "joint.json").read_text())
    own: dict[Module, float] = joint["alone"]
    k = kept(t, d / "joint")
    old = {named(p): f.read_bytes() for p, f in interfaces(d / "joint").items()}
    # Evenly along the roots in the order of the work that each needs with all that it imports.
    needs = {m: reach(k, m) & old.keys() for m in map(named, roots_of(AGDA))}
    cost = {m: sum(own[x] for x in ms) for m, ms in needs.items()}
    ranked = sorted(cost, key=lambda m: (cost[m], m))
    chosen = [ranked[round(i * (len(ranked) - 1) / (count - 1))] for i in range(count)]
    bad, spent, times, seen = 0, 0.0, 0, set[Module]()
    print("root\tmodules\tthis run, s\tits part of the run together, s\tresult")
    for m in chosen:
        with tempfile.TemporaryDirectory(prefix="caf10-") as tmp:
            unpack(Path(tmp) / "study")
            r = run(t, Path(tmp) / "study", Path(tmp) / "home", [m])
            new = {named(p): f.read_bytes() for p, f in interfaces(Path(tmp) / "study").items()}
        same = not r.error and new.keys() == needs[m] and all(old[x] == b for x, b in new.items())
        bad, spent, times, seen = bad + (not same), spent + r.seconds, times + len(new), seen | new.keys()
        print(f"{m}\t{len(new)}\t{r.seconds:.1f}\t{cost[m]:.1f}\t{r.error or ('the same interfaces' if same else 'OTHER INTERFACES')}", flush=True)
    print(f"{count} roots: {spent:.0f} s, {times} checks of {len(seen)} modules; the same {len(seen)} once each: {sum(own[x] for x in seen):.0f} s of the run together")
    print(f"all {len(cost)} roots one by one, by the times of the run together: {sum(cost.values()):.0f} s and {sum(map(len, needs.values()))} checks of {len(old)} modules, against {joint['seconds']:.0f} s")
    return 1 if bad else 0


def main() -> int:
    ap = argparse.ArgumentParser(prog="trial.py")
    ap.add_argument("--agda", choices=("pin", "v290"), default="pin")
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("kinds")
    sub.add_parser("orders")
    sub.add_parser("whole").add_argument("directory", type=Path)
    s = sub.add_parser("sample")
    s.add_argument("directory", type=Path)
    s.add_argument("count", type=int)
    a = ap.parse_args()
    t = tools(a.agda)
    match a.command:
        case "kinds": return kinds(t)
        case "orders": return orders(t)
        case "whole": return whole(t, a.directory.resolve())
        case _: return sample(t, a.directory.resolve(), a.count)


if __name__ == "__main__":
    sys.exit(main())
