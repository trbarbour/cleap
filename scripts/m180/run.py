#!/usr/bin/env python3
"""Step M180: the nearest change of an input over all alternatives, as PROTOCOL.md describes.

    python3 scripts/m180/run.py ask DIR [GROUP]   # writes DIR/runs.jsonl, one line for each request; with GROUP, only that group
    python3 scripts/m180/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m180/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M180Client Cleap.Bridge.M171Client` in the project and `lake build` here.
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
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = os.cpu_count() or 1
SEED = 180
QUERIES = 40
STEPS = 12
FAR = 120
"""An input is tried up to here. For every query generated below, no guard changes any more beyond (`settled`)."""
HEAD = "import Choices\nopen Cleap.Std Cleap.Bridge.NegTable\n"
STOPS = ("late", "lateLast", "behind", "alone")

Point = tuple[int, ...]
Sum = tuple[tuple[str, ...], int]
"""Names, each as often as it is added, and a constant."""
Guard = tuple[Sum, str, Sum]


@dataclass(frozen=True)
class Query:
    name: str
    inputs: tuple[str, ...]
    unknowns: tuple[str, ...]
    names: tuple[tuple[str, tuple[str, ...]], ...]
    """Each a sum of unknowns, inputs and names before it."""
    shared: tuple[Guard, ...]
    ways: tuple[tuple[tuple[Guard, ...], tuple[str, ...]], ...]
    """The guards and the result of each alternative."""
    most: int = 3
    """Every unknown is at most this."""

    def spelled(self, xs: Iterable[str]) -> tuple[str, ...]:
        """The names replaced by what they stand for."""
        known = dict(self.names)
        return tuple(y for x in xs for y in (self.spelled(known[x]) if x in known else (x,)))

    def lean(self) -> str:
        free = "".join(f"  let {x} : N := free\n" for x in (*self.inputs, *self.unknowns))
        lets = "".join(f"  let {x} : N := {added(parts)}\n" for x, parts in self.names)

        def side(s: Sum) -> str:
            return " + ".join([*s[0], *([str(s[1])] if s[1] or not s[0] else [])])

        def guards(gs: tuple[Guard, ...]) -> str:
            return "".join(f"atom!({side(a)} {r} {side(b)}) &> " for a, r, b in gs)

        outer = "".join(f"atom!({x} ≤ {self.most}) &> " for x in self.unknowns) + guards(self.shared)
        body = "".join(f"({guards(gs)}{added(r)}) <|> (" if i < len(self.ways) - 1 else f"{guards(gs)}{added(r)}" for i, (gs, r) in enumerate(self.ways)) + ")" * (len(self.ways) - 1)
        return (f"@[logic] def {self.name} : N :=\n{free}{lets}  {outer}({body})\n"
                f"#logic_graph {self.name} public {' '.join(self.inputs)}\n#logic_neg_table {self.name} rules [guardAtom, letFree, guardsClash, alternatives]\n")

    def ways_at(self, today: Point) -> frozenset[int]:
        """The alternatives with a result, by trying all unknowns."""
        env = dict(zip(self.inputs, today, strict=True))
        out: set[int] = set()
        for ys in product(range(self.most + 1), repeat=len(self.unknowns)):
            v = env | dict(zip(self.unknowns, ys, strict=True))

            def holds(gs: tuple[Guard, ...], v: dict[str, int] = v) -> bool:
                return all((x := self.value(a, v)) <= (y := self.value(b, v)) and (r == "≤" or x == y) for a, r, b in gs)

            if holds(self.shared):
                out |= {w for w, (gs, _) in enumerate(self.ways) if w not in out and holds(gs)}
        return frozenset(out)

    def value(self, s: Sum, v: dict[str, int]) -> int:
        return sum(v[x] for x in self.spelled(s[0])) + s[1]

    def settled(self, today: Point) -> bool:
        """Whether every guard with an input in it is decided once that input is `FAR` or more, whatever the unknowns are."""
        env = dict(zip(self.inputs, today, strict=True))
        for a, _, b in (*self.shared, *(g for gs, _ in self.ways for g in gs)):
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
        names = [("s", tuple(rng.choice(unknowns) for _ in range(rng.choice((2, 3)))))]
        if rng.random() < 0.5:
            names.append(("t", ("s", rng.choice((*unknowns, *inputs)))))
        said = [n for n, _ in names]

        def guard(said: list[str] = said, unknowns: tuple[str, ...] = unknowns, inputs: tuple[str, ...] = inputs) -> Guard:
            left = [rng.choice((*said, *said, *unknowns))] + ([rng.choice(inputs)] if rng.random() < 0.3 else [])
            right = [rng.choice(inputs)] if rng.random() < 0.6 else [rng.choice((*said, *unknowns))]
            if rng.random() < 0.5:
                left, right = right, left
            return ((tuple(left), rng.choice((0, 0, 1, 2, 3))), "=" if rng.random() < 0.3 else "≤", (tuple(right), rng.choice((0, 0, 1, 2))))

        ways = tuple((tuple(guard() for _ in range(rng.choice((2, 3)))), (rng.choice((*said, *unknowns)),)) for _ in range(rng.choice((2, 3, 4))))
        q = Query(f"g{len(out)}", inputs, unknowns, tuple(names), tuple(guard() for _ in range(rng.choice((1, 2)))), ways)
        points = [p for p in product(range(13), repeat=2) if not q.ways_at(p)]
        if points and len(points) < 169:
            out.append(q)
    return out


def steps() -> list[Query]:
    """The input `p` has to be `k · x + c` in each alternative, with `x` from 1 to 3 or up to `q`. In every third query the last alternative has the numbers of the first."""
    rng = random.Random(SEED + 1)
    out: list[Query] = []
    for j in range(STEPS):
        numbers = [(rng.randint(2, 7), rng.randint(0, 4)) for _ in range(rng.choice((2, 3)))]
        if j % 3 == 0:
            numbers[-1] = numbers[0]
        ways = tuple((((((("x",) * k), c), "=", (("p",), 0)), ((("x",), 0), "≤", (("q",), rng.randint(0, 1)))), ("x",) if i % 2 else ("s",)) for i, (k, c) in enumerate(numbers))
        out.append(Query(f"h{j}", ("p", "q"), ("x",), (("s", ("x", "x")),), ((((), 1), "≤", (("x",), 0)),), ways))
    return out


def points(q: Query) -> list[Point]:
    """Two points without a result and one with. Fixed by the query's place."""
    rng = random.Random(f"{SEED} {q.name}")
    every = list(product(range(13), repeat=len(q.inputs)))
    rng.shuffle(every)
    return [*[p for p in every if not q.ways_at(p)][:2], next(p for p in every if q.ways_at(p))]


@dataclass(frozen=True)
class Ask:
    group: str
    key: str
    lean: str
    declared: str
    names: tuple[str, ...]
    today: Point
    ways: Callable[[Point], frozenset[int]]
    count: int
    settled: bool = True


def chosen(*holds: bool) -> frozenset[int]:
    return frozenset(i for i, h in enumerate(holds) if h)


def ride(p: Point) -> frozenset[int]:
    people, most = p
    return chosen(any(people <= 7 * v for v in range(3, most + 1)), people <= 4 * most)


def boxes(p: Point) -> frozenset[int]:
    return chosen(p[0] in (6, 12, 18), p[0] in (10, 20))


def pair_up(p: Point) -> frozenset[int]:
    lo, hi = p
    # The first number is a, and the second is a + 3. `a` up to `hi` is enough, since the sum is at least `a`.
    def some(*, second: bool, small: bool) -> bool:
        return any(lo <= (t := 2 * (a + 3 * second)) and t + a <= hi and (not small or a + 3 <= 4) for a in range(hi + 1))

    return chosen(*(some(second=s, small=m) for s in (False, True) for m in (False, True)))


def eight(p: Point) -> frozenset[int]:
    return chosen(*(p[0] <= 5 * sum(w) + 2 * (3 - sum(w)) for w in product((0, 1), repeat=3)))


def stop(name: str) -> Callable[[Point], frozenset[int]]:
    return lambda p: chosen(p[0] <= 3, False) if name == "lateLast" else chosen(False, p[0] >= 9 if name == "alone" else p[0] <= 3)


def desk(p: Point) -> frozenset[int]:
    need, budget, lead = p
    return chosen(any(need <= mon and mon + tue <= budget and mon <= tue + lead for mon in range(9) for tue in range(4, 7)))


def asks() -> list[Ask]:
    def one(group: str, q: str, names: tuple[str, ...], p: Point, ways: Callable[[Point], frozenset[int]], count: int, declared: str = "", settled: bool = True, space: str = "Cleap.Bridge.M180Client.") -> Ask:
        return Ask(group, f"{q} {' '.join(map(str, p))}", f"{space}{q}.replyAny (Request.any ({space}{q}.input {' '.join(map(str, p))})) Cleap.Bridge.M180Client.run", declared, names, p, ways, count, settled)

    out = [one("ride", "ride", ("people", "most"), p, ride, 2) for p in product((0, 5, 8, 9, 13, 14, 20, 25), range(7))]
    out += [one("boxes", "boxes", ("size",), (n,), boxes, 2) for n in range(32)]
    out += [one("odd", "odd", ("extra",), (n,), lambda _: frozenset(), 2) for n in range(3)]
    out += [one("pairUp", "pairUp", ("lo", "hi"), p, pair_up, 4) for p in product((0, 3, 5, 6, 8, 9, 11, 14), (0, 2, 5, 7, 9, 12))]
    out += [one("eight", "eight", ("lo",), (n,), eight, 8) for n in range(12, 21)]
    out += [one("stops", q, ("need",), (n,), stop(q), 2) for q in STOPS for n in range(4, 12)]
    for group, q in [*(("random", q) for q in queries()), *(("steps", q) for q in steps())]:
        for k, p in enumerate(points(q)):
            out.append(one(group, q.name, q.inputs, p, q.ways_at, len(q.ways), "" if k else q.lean(), q.settled(p), ""))
    m171 = "Cleap.Bridge.M171Client."
    out += [one("M171", "shared", ("needMon", "budget", "lead"), p, desk, 1, space=m171) for p in product((3, 6, 7, 8, 9), (3, 9, 11, 13), (0, 2))]
    out += [one("M171", "crates", ("size",), (n,), lambda p: chosen(p[0] in (6, 12, 18)), 1, space=m171) for n in range(22)]
    return out


def command(i: int, a: Ask, rounds: int) -> str:
    return f'{a.declared}m180_ask "{i}" {rounds}{" compared" if a.group == "M171" else ""} {a.lean}\n'


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, picked: list[tuple[int, Ask]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M180\t") for r in [json.loads(x.removeprefix("M180\t"))]}
    if missing := [a.key for i, a in picked if i not in replies]:
        sys.exit(f"no line for {missing}")
    path.write_text("".join(json.dumps({"index": i, "group": a.group, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in picked))
    print(f"{len(picked)} requests")


def ask(out: Path, group: str) -> None:
    picked = [(i, a) for i, a in enumerate(asks()) if a.group.startswith(group)]
    # A query's requests stay together, since the first of them declares it.
    blocks: list[list[tuple[int, Ask]]] = []
    for i, a in picked:
        if a.declared or not blocks or a.group not in ("random", "steps"):
            blocks.append([])
        blocks[-1].append((i, a))
    files = {f"ask{part}": HEAD + "".join(command(i, a, 1) for b in blocks[part::JOBS] for i, a in b) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", picked, said)


def time(out: Path) -> None:
    picked = [(i, a) for i, a in enumerate(asks()) if a.group in ("ride", "boxes", "pairUp", "eight", "stops") and not a.ways(a.today)]
    record(out / "times.jsonl", picked, lean(out, "time", HEAD + "".join(command(i, a, 5) for i, a in picked)))


@dataclass(frozen=True)
class Truth:
    """The nearest number with a result in one direction, and the alternatives that have one there."""
    n: int | None
    ways: frozenset[int]


def judge(a: Ask, place: int, up: bool, said: dict[str, Any], right: Truth) -> list[str]:
    """What is wrong with one answer."""
    def at(n: int) -> frozenset[int]:
        return a.ways((*a.today[:place], n, *a.today[place + 1:]))

    def before(n: int) -> bool:
        """Whether nothing nearer than `n` has a result."""
        return right.n is None or (n <= right.n if up else right.n <= n)

    match said["kind"]:
        case "exactly":
            return [] if said["n"] == right.n and said["way"] in right.ways else [f"exactly {said['n']} by {said['way']}, not {right}"]
        case "enough":
            bad = [] if said["way"] in at(said["n"]) and (said["n"] > a.today[place]) == up else [f"{said['n']} by {said['way']} isn't enough"]
            return bad + ([] if said["least"] is None or before(said["least"]) else [f"at least {said['least']}, but {right}"]) + ([] if said["open_"] else ["nothing is open"])
        case "atLeast":
            return ([] if before(said["least"]) else [f"at least {said['least']}, but {right}"]) + ([] if said["open_"] else ["nothing is open"])
        case "never":
            return [] if right.n is None else [f"never, but {right}"]
        case "undecided":
            return [] if said["open_"] else ["nothing is open"]
        case k:
            return [k]


def changed(said: dict[str, Any], count: int) -> list[dict[str, Any]]:
    """Wrong answers made from a right and exact one: the number one further or one nearer, and each other alternative. `never` becomes a number, and a number becomes `never`."""
    if said["kind"] == "never":
        return [{**said, "kind": "exactly", "n": 1, "way": 0}]
    return [{**said, "n": said["n"] + d} for d in (1, -1)] + [{**said, "way": w} for w in range(count) if w != said["way"]] + [{**said, "kind": "never"}]


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    wrong: list[str] = []
    missed: list[str] = []
    kinds: dict[str, Counter[str]] = {}
    alone: dict[int, list[tuple[int, int]]] = {}
    later = ties = apart = same = made = seen = 0
    for r in rows:
        a = every[r["index"]]
        assert (a.group, a.key) == (r["group"], r["key"])
        ways = cache(a.ways)
        k = kinds.setdefault(a.group, Counter())
        k["asked"] += 1
        k[r["said"]] += 1
        if r["said"] == "table" and a.group == "stops" and not ways(a.today):
            continue  # The trap stops the plain search at today's number already, so there is no line about a change.
        if r["said"] not in ("yes", "no") or (r["said"] == "yes") != bool(ways(a.today)):
            wrong.append(f"{a.group}, {a.key}: says {r['said']}")
        if not a.settled:
            wrong.append(f"{a.group}, {a.key}: numbers up to {FAR} aren't enough to judge it")
        for x in r["inputs"]:
            if x["same"] is not None:
                same += x["same"]
                k["same" if x["same"] else "another"] += 1
                if not x["same"]:
                    wrong.append(f"{a.key}, input {x['input']}: another text than the command's")
                continue
            place = len(a.names) - 1 - x["input"]  # the last public one first
            nearest: list[Truth] = []
            for up, said in ((True, x["up"]), (False, x["less"])):
                numbers = range(a.today[place] + 1, FAR + 1) if up else range(a.today[place] - 1, -1, -1)
                right = next((Truth(n, w) for n in numbers if (w := ways((*a.today[:place], n, *a.today[place + 1:])))), Truth(None, frozenset()))
                nearest.append(right)
                name = f"{a.group}, {a.key}, {a.names[place]} {'up' if up else 'down'}"
                wrong += [f"{name}: {b}" for b in judge(a, place, up, said, right)]
                k[said["kind"]] += 1
                for bad in changed(said, a.count) if said["kind"] in ("exactly", "never") else []:
                    if bad["kind"] == "exactly" and bad["n"] == right.n and bad["way"] in right.ways:
                        continue  # A tie: that is right too.
                    made += 1
                    seen += bool(judge(a, place, up, bad, right))
                if said["kind"] not in ("exactly", "never"):
                    missed.append(f"{name}: {said['kind']} {said['n']}, at least {said['least']}, open {[w + 1 for w in said['open_']]}; right is {right.n}")
                if said["kind"] == "exactly":
                    ties += len(right.ways) > 1
                    later += said["way"] != min(right.ways)
                alone.setdefault(a.count, []).append((sum(said["searches"]), sum(said["alone"])))
            if all(t.n is not None for t in nearest) and not nearest[0].ways & nearest[1].ways:
                apart += 1
    print(f"{'group':8s} {'asked':>5s} {'yes':>4s} {'no':>4s} {'table':>5s} | {'exactly':>7s} {'never':>6s} {'enough':>6s} {'atLeast':>7s} {'other':>6s}")
    for g, k in kinds.items():
        other = sum(n for x, n in k.items() if x not in ("asked", "yes", "no", "table", "exactly", "never", "enough", "atLeast", "same"))
        print(f"{g:8s} {k['asked']:5d} {k['yes']:4d} {k['no']:4d} {k['table']:5d} | {k['exactly']:7d} {k['never']:6d} {k['enough']:6d} {k['atLeast']:7d} {other:6d}")
    print(f"\nexact answers where several alternatives are nearest: {ties}; one that isn't the first of them is named: {later}")
    print(f"inputs where a smaller and a larger number help, by different alternatives: {apart}")
    print(f"lines without choices that are the command's, letter by letter: {same}")
    print(f"wrong answers made for a control: {made}, noticed: {seen}")
    print("\nalternatives: directions, searches in all, and if each alternative were asked for its own nearest number")
    for n, xs in sorted(alone.items()):
        print(f"  {n}: {len(xs):4d} {sum(x for x, _ in xs):5d} {sum(y for _, y in xs):5d}; most in one direction {max(x for x, _ in xs)}, {max(y for _, y in xs)}")
    if times:
        time_table([(every[r["index"]], r) for r in map(json.loads, times.read_text().splitlines())])
    print(f"\nneither exact nor never: {len(missed)}" + "".join(f"\n  {x}" for x in missed))
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


def time_table(rows: list[tuple[Ask, dict[str, Any]]]) -> None:
    def shown(xs: list[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):7.1f} {ys[len(ys) * 95 // 100]:7.1f} {ys[-1]:7.1f}" if ys else ""

    print("\nms, median of five: middle, 95%, slowest")
    for g in dict.fromkeys(a.group for a, _ in rows):
        mine = [(a, r) for a, r in rows if a.group == g]
        inputs = [(a, x) for a, r in mine for x in r["inputs"]]
        each = [median(us) / 1000 for _, x in inputs for d in (x["up"], x["less"]) for us in zip(*d["searchUs"], strict=True)]
        whole = [(median(x["us"]) / 1000, sum(median(us) / 1000 for d in (x["up"], x["less"]) for us in zip(*d["searchUs"], strict=True))) for _, x in inputs]
        print(f"  {g:7s} {mine[0][0].count} alternatives, {len(inputs)} inputs")
        print(f"    plain reply                              {shown([median(r['plainUs']) / 1000 for _, r in mine])}")
        print(f"    one input                                {shown([t for t, _ in whole])}")
        print(f"      of that, not in the searches           {shown([t - s for t, s in whole])}")
        print(f"      searches, one alternative, one direction {shown(each)}")
    late = sorted(((median(x["us"]) / 1000, a.key, a.names[len(a.names) - 1 - x["input"]]) for a, r in rows for x in r["inputs"]), reverse=True)
    print(f"\ninputs over a second: {sum(t > 1000 for t, _, _ in late)} of {len(late)}")
    for t, key, name in late:
        if t > 1000:
            print(f"  {key}, {name}: {t:.0f}")
    print(f"inputs over 100 ms on top of the plain reply: {sum(t > 100 for t, _, _ in late)} of {len(late)}")
    for t, key, name in late:
        if t > 100:
            print(f"  {key}, {name}: {t:.0f}")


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
