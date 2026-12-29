#!/usr/bin/env python3
"""Step M171: how an input has to change where the query names its sums, as PROTOCOL.md describes.

    python3 scripts/m171/run.py ask DIR [GROUP]   # writes DIR/runs.jsonl, one line for each request; with GROUP, only that group
    python3 scripts/m171/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m171/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M171Client` in the project and `lake build` here.
"""

from __future__ import annotations

import json
import os
import random
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = os.cpu_count() or 1
SEED = 171
QUERIES = 40
STEPS = 10
FAR = 120
"""An input is tried up to here. For every query generated below, no guard changes any more beyond (`settled`)."""
GENERATED = ("random", "steps")
FORMS = ("shared", "written", "explicit")
HEAD = "import Changes\nopen Cleap.Std Cleap.Bridge.NegTable Cleap.Bridge.M171Client\n"

Sum = tuple[tuple[str, ...], int]
"""Names, each as often as it is added, and a constant."""


@dataclass(frozen=True)
class Query:
    name: str
    inputs: tuple[str, ...]
    unknowns: tuple[str, ...]
    names: tuple[tuple[str, tuple[str, ...]], ...]
    """Each a sum of unknowns, inputs and names before it."""
    guards: tuple[tuple[Sum, str, Sum], ...]
    result: tuple[str, ...]
    most: int = 3
    """Every unknown is at most this."""

    def spelled(self, xs: Iterable[str]) -> tuple[str, ...]:
        """The names replaced by what they stand for."""
        known = dict(self.names)
        return tuple(y for x in xs for y in (self.spelled(known[x]) if x in known else (x,)))

    def lean(self, form: str) -> str:
        free = "".join(f"  let {x} : N := free\n" for x in (*self.inputs, *self.unknowns))

        def out(xs: tuple[str, ...]) -> tuple[str, ...]:
            return self.spelled(xs) if form == "written" else xs

        def side(s: Sum) -> str:
            return " + ".join([*out(s[0]), *([str(s[1])] if s[1] or not s[0] else [])])

        lets, equations = "", []
        for x, parts in self.names:
            if form == "shared":
                lets += f"  let {x} : N := {added(parts)}\n"
            elif form == "explicit":
                lets += f"  let {x} : N := free\n"
                equations.append(f"atom!({x} = {' + '.join(parts)})")
        guards = [f"atom!({x} ≤ {self.most})" for x in self.unknowns] + equations + [f"atom!({side(a)} {r} {side(b)})" for a, r, b in self.guards]
        name = f"{self.name}_{form}"
        return (f"@[logic] def {name} : N :=\n{free}{lets}  {' &> '.join(guards)} &> {added(out(self.result))}\n"
                f"#logic_graph {name} public {' '.join(self.inputs)}\n#logic_neg_table {name} rules [guardAtom, letFree]\n")

    def possible(self, today: tuple[int, ...]) -> bool:
        """Whether there is a result, by trying all unknowns."""
        env = dict(zip(self.inputs, today, strict=True))
        gs = [(self.spelled(a[0]), a[1], r, self.spelled(b[0]), b[1]) for a, r, b in self.guards]
        for ys in product(range(self.most + 1), repeat=len(self.unknowns)):
            v = env | dict(zip(self.unknowns, ys, strict=True))
            if all((l := sum(v[x] for x in a) + j) <= (g := sum(v[x] for x in b) + k) and (r == "≤" or l == g) for a, j, r, b, k in gs):
                return True
        return False

    def settled(self, today: tuple[int, ...]) -> bool:
        """Whether every guard with an input in it is decided once that input is `FAR` or more, whatever the unknowns are. So `never` is known from the numbers up to `FAR`."""
        env = dict(zip(self.inputs, today, strict=True))
        for a, r, b in self.guards:
            la, lb = self.spelled(a[0]), self.spelled(b[0])
            rest = a[1] + b[1] + sum(self.most if x in self.unknowns else env[x] for x in (*la, *lb))
            if any(la.count(x) != lb.count(x) for x in self.inputs) and rest >= FAR:
                return False
        return True


def added(xs: tuple[str, ...]) -> str:
    return xs[0] if len(xs) == 1 else f"(add {xs[0]} {added(xs[1:])})"


def queries() -> list[Query]:
    rng = random.Random(SEED)
    out: list[Query] = []
    while len(out) < QUERIES:
        unknowns = ("x", "y", "z")[: rng.choice((2, 3))]
        inputs = ("p", "q")
        names: list[tuple[str, tuple[str, ...]]] = []
        for x in ("s", "t", "u")[: rng.choice((2, 3))]:
            pool = (*unknowns, *(n for n, _ in names), *(n for n, _ in names))
            parts = [rng.choice(pool) for _ in range(rng.choice((2, 3)))]
            if rng.random() < 0.25:
                parts.append(rng.choice(inputs))
            names.append((x, tuple(parts)))
        said = [n for n, _ in names]

        def refs(said: list[str] = said, unknowns: tuple[str, ...] = unknowns, inputs: tuple[str, ...] = inputs) -> list[str]:
            return [rng.choice((*said, *said, *unknowns))] + ([rng.choice(inputs)] if rng.random() < 0.5 else [])

        guards: list[tuple[Sum, str, Sum]] = []
        for _ in range(rng.choice((3, 4))):
            left, right = refs(), refs()
            if rng.random() < 0.5:
                right = [rng.choice(inputs)]
            if rng.random() < 0.5:
                left, right = right, left
            guards.append(((tuple(left), rng.choice((0, 0, 1, 2, 3))), "=" if rng.random() < 0.25 else "≤", (tuple(right), rng.choice((0, 0, 1, 2)))))
        q = Query(f"g{len(out)}", inputs, unknowns, tuple(names), tuple(guards), tuple(said))
        used = Counter(x for a, _, b in guards for x in {*a[0], *b[0]})
        if not any(used[x] > 1 for x in said):
            continue
        points = [p for p in product(range(13), repeat=2) if not q.possible(p)]
        if points and len(points) < 169:
            out.append(q)
    return out


def steps() -> list[Query]:
    """Queries whose input `p` has to be one of a few numbers with gaps between them: `2 · (k · x) + y + c = p`, with `y` at most `x`."""
    rng = random.Random(SEED + 1)
    out: list[Query] = []
    for j in range(STEPS):
        k, c = rng.randint(1, 3), rng.randint(0, 4)
        names = (("s", ("x",) * k + ("x",)), ("t", ("s", "s")), ("u", ("t", "y", *(("q",) if rng.random() < 0.5 else ()))))
        out.append(Query(f"h{j}", ("p", "q"), ("x", "y"), names, (((("u",), c), "=", (("p",), 0)), ((("y",), 0), "≤", (("x",), 0)), ((("s",), 0), "≤", (("q", "x"), rng.randint(2, 6)))), ("s", "u")))
    return out


def points(q: Query) -> list[tuple[int, ...]]:
    """Two points without a result and one with. Fixed by the query's place."""
    rng = random.Random(f"{SEED} {q.name}")
    every = list(product(range(13), repeat=len(q.inputs)))
    rng.shuffle(every)
    return [*[p for p in every if not q.possible(p)][:2], next(p for p in every if q.possible(p))]


@dataclass(frozen=True)
class Ask:
    group: str
    key: str
    form: str
    lean: str
    declared: str
    names: tuple[str, ...]
    today: tuple[int, ...]
    possible: Callable[[tuple[int, ...]], bool]
    settled: bool = True


def desk(p: tuple[int, ...]) -> bool:
    need, budget, lead = p
    return any(need <= mon and mon + tue <= budget and mon <= tue + lead for mon in range(9) for tue in range(4, 7))


def small(p: tuple[int, ...]) -> bool:
    return p[0] <= 8


def crate(p: tuple[int, ...]) -> bool:
    return p[0] in (6, 12, 18)


def asks() -> list[Ask]:
    def one(group: str, q: str, names: tuple[str, ...], p: tuple[int, ...], possible: Callable[[tuple[int, ...]], bool], declared: str = "", form: str = "", settled: bool = True) -> Ask:
        return Ask(group, f"{q} {' '.join(map(str, p))}", form or q, f"{q}.replyAny (Request.any ({q}.input {' '.join(map(str, p))})) run", declared, names, p, possible, settled)

    out = [one("LU7", q, ("needMon",), (n,), small) for q in ("named", "direct") for n in range(7, 12)]
    out += [one("desk", q, ("needMon", "budget", "lead"), p, desk) for q in FORMS for p in product((3, 6, 7, 8, 9), (3, 9, 11, 13), (0, 2))]
    out += [one("crates", "crates", ("size",), (n,), crate) for n in range(22)]
    out += [one("odd", "odd", ("extra",), (n,), lambda _: False) for n in range(3)]
    for group, q in [*(("random", q) for q in queries()), *(("steps", q) for q in steps())]:
        for form in FORMS:
            for k, p in enumerate(points(q)):
                out.append(one(group, f"{q.name}_{form}", q.inputs, p, q.possible, "" if k else q.lean(form), form, q.settled(p)))
    return out


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Ask]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M171\t") for r in [json.loads(x.removeprefix("M171\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {missing}")
    path.write_text("".join(json.dumps({"index": i, "group": a.group, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} requests")


def ask(out: Path, group: str) -> None:
    chosen = [(i, a) for i, a in enumerate(asks()) if a.group.startswith(group)]
    # A query's requests stay together, since the first of them declares it.
    blocks: list[list[tuple[int, Ask]]] = []
    for i, a in chosen:
        if a.declared or not blocks or a.group not in GENERATED:
            blocks.append([])
        blocks[-1].append((i, a))
    files = {f"ask{part}": HEAD + "".join(f'{a.declared}m171_ask "{i}" 1 {a.lean}\n' for b in blocks[part::JOBS] for i, a in b) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", chosen, said)


def time(out: Path) -> None:
    chosen = [(i, a) for i, a in enumerate(asks()) if a.group in ("LU7", "desk", "crates") and not a.possible(a.today)]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(f'm171_ask "{i}" 5 {a.lean}\n' for i, a in chosen)))


def expected(a: Ask, i: int) -> tuple[str, str]:
    """What is right for an input, up and down, by trying numbers."""
    def at(n: int) -> bool:
        return a.possible((*a.today[:i], n, *a.today[i + 1:]))

    up = next((n for n in range(a.today[i] + 1, FAR + 1) if at(n)), None)
    down = next((n for n in range(a.today[i] - 1, -1, -1) if at(n)), None)
    return tuple("never" if n is None else f"exactly {n}" for n in (up, down))  # type: ignore[return-value]


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    wrong: list[str] = []
    kinds: dict[tuple[str, str], Counter[str]] = {}
    today: Counter[tuple[str, str]] = Counter()
    holes = 0
    for r in rows:
        a = every[r["index"]]
        assert (a.group, a.key) == (r["group"], r["key"])
        k = kinds.setdefault((a.group, a.form), Counter())
        k["asked"] += 1
        k[r["said"]] += 1
        if r["said"] not in ("yes", "no") or (r["said"] == "yes") != a.possible(a.today):
            wrong.append(f"{a.group}, {a.key}: says {r['said']}")
        if not a.settled:
            wrong.append(f"{a.group}, {a.key}: numbers up to {FAR} aren't enough to judge it")
        for x in r["inputs"]:
            i = x["input"]  # the last public one first
            place = len(a.names) - 1 - i
            right, got = expected(a, place), (x["up"], x["less"])
            for g, w in zip(got, right, strict=True):
                k[g.split()[0].rstrip(":")] += 1
                if g != w:
                    wrong.append(f"{a.group}, {a.key}, {a.names[place]}: {g}, not {w}")
            k["searches"] = max(k["searches"], *x["searches"])
            if all(w != "never" for w in right):
                holes += 1
            if x["installed"] is not None:
                today[a.group, "the same" if tuple(x["installed"]) == got else "another"] += 1
            else:
                today[a.group, "not read"] += 1
    print(f"{'group, form':18s} {'asked':>5s} {'yes':>4s} {'no':>4s} | {'exactly':>7s} {'never':>6s} {'other':>6s} | most searches")
    for (g, f), k in kinds.items():
        done = k["exactly"] + k["never"]
        print(f"{g + ', ' + f:18s} {k['asked']:5d} {k['yes']:4d} {k['no']:4d} | {k['exactly']:7d} {k['never']:6d} {sum(k[x] for x in ('atLeast', 'undecided', 'unread')):6d} | {k['searches']}")
        assert done or not k["no"]
    print(f"\ninputs where a smaller and a larger number both have a result: {holes}")
    print("\nthe same inputs in `#logic_neg_find (changing := x)` today:")
    for (g, how), n in sorted(today.items()):
        print(f"  {n:4d} {g}: {how}")
    # The three forms of one query at one point are to say the same.
    said: dict[tuple[str, ...], set[str]] = {}
    for r in rows:
        a = every[r["index"]]
        if a.group in ("desk", *GENERATED):
            said.setdefault((a.group, a.key.split()[0].split("_")[0] if a.group in GENERATED else "", *map(str, a.today)), set()).add(json.dumps([(x["up"], x["less"]) for x in r["inputs"]]))
    print(f"\nrequests in three forms: {len(said)}, with different answers: {sum(len(x) > 1 for x in said.values())}")
    if times:
        time_table([(every[r["index"]], r) for r in map(json.loads, times.read_text().splitlines())])
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


def time_table(rows: list[tuple[Ask, dict[str, Any]]]) -> None:
    def shown(xs: list[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}"

    print("\nms, median of five: middle, 95%, slowest")
    for f in dict.fromkeys(a.form for a, _ in rows):
        mine = [r for a, r in rows if a.form == f]
        print(f"  {f:9s} plain reply      {shown([median(r['plainUs']) / 1000 for r in mine])}")
        print(f"  {'':9s} one input        {shown([median(x['us']) / 1000 for r in mine for x in r['inputs']])}")
        if old := [median(x["installedUs"]) / 1000 for r in mine for x in r["inputs"] if x["installedUs"]]:
            print(f"  {'':9s} the same, today  {shown(old)}")
    slow = [(median(x["us"]) / 1000, a, x["input"]) for a, r in rows for x in r["inputs"]]
    late = [s for s in slow if s[0] > 100]
    print(f"\ninputs that take more than 100 ms on top of the plain reply: {len(late)} of {len(slow)}")
    for t, a, i in late:
        print(f"  {a.key}, {a.names[len(a.names) - 1 - i]}: {t:.0f}")
    lost = [(median(x["us"]) - median(x["installedUs"])) / 1000 for _, r in rows for x in r["inputs"] if x["installedUs"]]
    if lost:
        print(f"\nagainst the command's reader, paired, ms: {shown(lost)}; more than 100 ms slower: {sum(d > 100 for d in lost)}")


def main(args: list[str]) -> None:
    match args:
        case ["ask", out, *group]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve(), "".join(group))
        case ["time", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            time(Path(out).resolve())
        case ["tables", path, *times]:
            tables(Path(path), Path(times[0]) if times else None)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
