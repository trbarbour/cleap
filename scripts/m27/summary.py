#!/usr/bin/env python3
"""Step M27: checks the runs of `run.sh` against an elimination written apart from the Lean one, and prints the counts.

    summary.py DIR [--write]

The elimination here has its own code and its own arithmetic. Each run must end the same way with the same work and the same vector, and each
vector is checked against the rows as they were drawn. `outcomes.tsv` beside this file has every system on which the four ways differ in
their ending or their vector: a run must agree with it, `--write` makes it anew. No package is needed."""
from __future__ import annotations

import ast
import sys
from collections import Counter
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = 10**9
LIMITS = (200, 500)
COUNT = 10000
NAMED = ("E:690", "E:926", "E:3288")
Guard = tuple[list[int], int]
Table = list[list[int]]


@dataclass(frozen=True)
class Way:
    """Whether the next unknown is the one that leaves the fewest rows, and whether the rows are looked through before a step."""
    fewest: bool
    scan: bool


OLD, FEWEST, SCAN, BOTH = WAYS = (Way(False, False), Way(True, False), Way(False, True), Way(True, True))
NAMES = {OLD: "old order", FEWEST: "fewest rows (M22)", SCAN: "old order, looking (M24)", BOTH: "fewest rows, looking"}


@dataclass(frozen=True)
class Run:
    ending: str
    vector: list[int] | None
    work: tuple[int, int, int]
    time: int = 0

    @property
    def kind(self) -> str:
        return self.ending.split(":")[0]


@dataclass(frozen=True)
class Line:
    name: str
    open: bool
    runs: dict[tuple[int, Way], Run]
    rows: list[Guard]


def run_of(f: list[str]) -> Run:
    a, b, c = map(int, f[2].split("/"))
    return Run(f[0], None if f[1] == "-" else ast.literal_eval(f[1]), (a, b, c), int(f[3]))


def read(where: Path) -> tuple[list[Line], Counter[str]]:
    """The systems that reach the elimination, and what the finder said of the others."""
    log = (where / "peak.log").read_text().splitlines()
    failed = [entry for entry in log if entry.split("\t")[1:2] != ["exit 0"]]
    assert not failed and len(log) == 4, f"processes failed or are missing: {failed or log}"
    keys = [(k, w) for k in LIMITS for w in WAYS]
    lines: list[Line] = []
    kinds: Counter[str] = Counter()
    names: list[str] = []
    for path in where.glob("guards.*.out"):
        for text in path.open():
            f = text.rstrip("\n").split("\t")
            names.append(f[0])
            kinds[f[1]] += 1
            if f[1] in ("pair", "two"):
                continue
            assert f[1] in ("open", "closed") and len(f) == 3 + 4 * len(keys), f
            lines.append(Line(f[0], f[1] == "open", {key: run_of(f[2 + 4 * i:6 + 4 * i]) for i, key in enumerate(keys)}, ast.literal_eval(f[-1])))
    assert sorted(names) == sorted(f"E:{i}" for i in range(COUNT)), f"{len(names)} systems, not the {COUNT} expected"
    return sorted(lines, key=lambda x: int(x.name[2:])), kinds


# The independent elimination. A row is its coefficients, its constant and its multipliers, in one list.

def refutes(rows: list[Guard], ls: list[int]) -> bool:
    """The check of the rule, on the rows as they were drawn: no negative multiplier, no negative coefficient in the sum, a constant over zero."""
    return (len(ls) == len(rows) and min(ls) >= 0 and sum(l * k for l, (_, k) in zip(ls, rows)) > 0
            and all(sum(l * cs[j] for l, (cs, _) in zip(ls, rows)) >= 0 for j in range(len(rows[0][0]))))


def after(table: Table, j: int) -> int:
    """How many rows the step on the unknown `j` leaves."""
    up, down = sum(r[j] > 0 for r in table), sum(r[j] < 0 for r in table)
    return len(table) - up - down + up * down


Choice = Callable[[Table, Sequence[int]], int]


def eliminate(rows: list[Guard], choice: Choice, scan: bool, limit: int) -> Run:
    n, m = len(rows[0][0]), len(rows)
    table = [[*cs, k, *(int(i == g) for g in range(m))] for i, (cs, k) in enumerate(rows)]
    table += [[*(-int(i == j) for i in range(n)), 0, *[0] * m] for j in range(n)]
    combos, most, size, left = 0, len(table), max(abs(x) for r in table for x in r), list(range(n))
    assert most <= limit
    while left:
        if scan:  # from the start on, though the finder leaves two scans out
            for r in table:
                if r[n] > 0 and min(r[:n]) >= 0:
                    assert refutes(rows, r[n + 1:])
                    return Run("sum", r[n + 1:], (combos, most, size))
        j = choice(table, left)
        left.remove(j)
        if not left:
            # the row that bounds most, the first of them: compare k/|c| by products
            keep = [r for r in table if r[j] == 0]
            for sign in (1, -1):
                best = None
                for r in table:
                    if r[j] * sign > 0 and (best is None or r[n] * abs(best[j]) > best[n] * abs(r[j])):
                        best = r
                if best is not None:
                    keep.append(best)
            table = keep
        up, down = [r for r in table if r[j] > 0], [r for r in table if r[j] < 0]
        new, rest = len(up) * len(down), after(table, j)
        if combos + new > limit:
            return Run(f"stop:combos:{j}:{combos + new}", None, (combos, most, size))
        if rest > limit:
            return Run(f"stop:rows:{j}:{rest}", None, (combos, most, size))
        table = [r for r in table if r[j] == 0] + [[-q[j] * x + p[j] * y for x, y in zip(p, q)] for p in up for q in down]
        combos += new
        top = max((abs(x) for r in table for x in r), default=0)
        if top > SIZE:
            return Run(f"stop:size:{j}:{top}", None, (combos, most, size))
        most, size = max(most, rest), max(size, top)
    found = next((r[n + 1:] for r in table if r[n] > 0), None)
    return Run("miss" if found is None else "sum", found, (combos, most, size))


def first(_: Table, left: Sequence[int]) -> int:
    return left[0]


def fewest(table: Table, left: Sequence[int]) -> int:
    return min(left, key=lambda j: (after(table, j), j)) if len(left) > 1 else left[0]


def fixed(order: Sequence[int]) -> Choice:
    return lambda _, left: next(j for j in order if j in left)


def compare(lines: list[Line]) -> None:
    count = 0
    for line in lines:
        for (limit, way), run in line.runs.items():
            got = eliminate(line.rows, fewest if way.fewest else first, way.scan, limit)
            assert (got.ending, got.vector, got.work) == (run.ending, run.vector, run.work), (line.name, limit, way, got, run)
            assert run.vector is None or refutes(line.rows, run.vector), (line.name, limit, way, run)
            assert max(run.work[:2]) <= limit and run.work[2] <= SIZE
            count += 1
        # what is proved: an end without a sum is final, for every way and limit; and what looking may change
        kinds = {run.kind for run in line.runs.values()}
        assert not {"sum", "miss"} <= kinds, line.name
        for limit in LIMITS:
            for plain, looking in ((OLD, SCAN), (FEWEST, BOTH)):
                a, b = line.runs[limit, plain], line.runs[limit, looking]
                assert (b.ending, b.vector) == (a.ending, a.vector) or (b.kind == "sum" and a.kind != "miss"), (line.name, limit)
                assert all(x <= y for x, y in zip(b.work, a.work)), (line.name, limit)
    print(f"{count} runs are the same as the independent ones; every vector passes the check on the rows as they were drawn")


def middle(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, in all {sum(xs)}" if xs else "none"


def names(lines: list[Line]) -> str:
    return f"{len(lines)}: " + (" ".join(line.name[2:] for line in lines) or "none")


def report(lines: list[Line], limit: int) -> None:
    def having(some: list[Line], way: Way, kind: str = "sum") -> list[Line]:
        return [x for x in some if x.runs[limit, way].kind == kind]

    print(f"\n== limit {limit}")
    for only_open in (True, False):
        some = [x for x in lines if x.open or not only_open]
        print(f"E, {'open after the table' if only_open else 'all that the pairs leave'}: {len(some)}")
        for way in WAYS:
            kinds = Counter(x.runs[limit, way].kind for x in some)
            print(f"  {NAMES[way]}: sum {kinds['sum']}, none {kinds['miss']}, stopped {kinds['stop']}")
        print("  stops by limit:", dict(Counter((NAMES[w], x.runs[limit, w].ending.split(":")[1]) for x in some for w in WAYS if x.runs[limit, w].kind == "stop")))
        sets = Counter("".join("+" if x.runs[limit, w].kind == "sum" else "-" for w in WAYS) for x in some)
        print("  which of the four ways, in that order, has a sum:", dict(sorted(sets.items())))
        for a, b in ((OLD, BOTH), (FEWEST, BOTH), (SCAN, BOTH), (SCAN, FEWEST)):
            pairs = Counter((x.runs[limit, a].kind, x.runs[limit, b].kind) for x in some)
            print(f"  {NAMES[a]} -> {NAMES[b]}: " + ", ".join(f"{p} | {q} {k}" for (p, q), k in sorted(pairs.items())))
            for p, q in sorted(pairs):
                if p != q:
                    print(f"    {p} -> {q}, " + names([x for x in some if (x.runs[limit, a].kind, x.runs[limit, b].kind) == (p, q)]))
        print(f"  still stopped with both, {names(having(some, BOTH, 'stop'))}")
        for way in (FEWEST, SCAN):
            both = [x for x in having(some, way) if x.runs[limit, BOTH].kind == "sum"]
            print(f"  other multipliers than {NAMES[way]}: {sum(x.runs[limit, way].vector != x.runs[limit, BOTH].vector for x in both)} of {len(both)}")
        for way in (FEWEST, SCAN, BOTH):
            both = [x for x in having(some, OLD) if x.runs[limit, way].kind == "sum"]
            print(f"  {NAMES[way]}, other multipliers than {NAMES[OLD]}: {sum(x.runs[limit, way].vector != x.runs[limit, OLD].vector for x in both)} of {len(both)}")
    common = [x for x in lines if all(x.runs[limit, w].kind == "sum" for w in WAYS)]
    print(f"the {len(common)} systems where all four have a sum, largest multiplier:")
    for way in WAYS:
        print(f"  {NAMES[way]}: {middle([max(x.runs[limit, way].vector or [0]) for x in common])}")
    for only_open in (False, True):
        some = [x for x in lines if x.open or not only_open]
        for way in WAYS:
            print(f"{NAMES[way]}, {'open' if only_open else 'all'}: combinations {middle([x.runs[limit, way].work[0] for x in some])}; "
                  f"microseconds {middle([x.runs[limit, way].time for x in some])}")
    print(f"combinations, {NAMES[BOTH]} against {NAMES[SCAN]}: " + spread(lines, limit, SCAN))
    print(f"combinations, {NAMES[BOTH]} against {NAMES[FEWEST]}: " + spread(lines, limit, FEWEST))
    # the old order first, and both only where it stops: every old reply but the stops is kept
    for start in (OLD, SCAN):
        charged = [x.runs[limit, start].work[0] + (x.runs[limit, BOTH].work[0] if x.runs[limit, start].kind == "stop" else 0) for x in lines]
        reply = Counter((x.runs[limit, start] if x.runs[limit, start].kind != "stop" else x.runs[limit, BOTH]).kind for x in lines if x.open)
        print(f"{NAMES[start]}, then {NAMES[BOTH]} where it stops: open {dict(reply)}; combinations {middle(charged)}")


def spread(lines: list[Line], limit: int, way: Way) -> str:
    """Where neither stops."""
    some = [(x.runs[limit, BOTH].work[0], x.runs[limit, way].work[0], x.name) for x in lines if "stop" not in (x.runs[limit, BOTH].kind, x.runs[limit, way].kind)]
    a, b, name = max(some, key=lambda t: t[0] - t[1])
    return (f"{len(some)} that neither stops: fewer {sum(a < b for a, b, _ in some)}, the same {sum(a == b for a, b, _ in some)}, more {sum(a > b for a, b, _ in some)}; "
            f"the worst {name}, {b} to {a}")


def show(r: Run) -> str:
    return f"{r.ending} {r.work[0]}" + (f" {r.vector}".replace(", ", ",") if r.vector else "")


def named(lines: list[Line]) -> None:
    print("\n== the named systems")
    for x in lines:
        if x.name in NAMED:
            for limit in LIMITS:
                for way in WAYS:
                    print(f"{x.name} {limit} {NAMES[way]}: {show(x.runs[limit, way])}")


def every_order(lines: list[Line], limit: int) -> None:
    """The systems that both leave stopped, and the named ones, in every fixed order with scans. By the independent elimination alone."""
    print(f"\n== every fixed order, looking, at {limit}")
    for x in lines:
        if x.name in NAMED or x.runs[limit, BOTH].kind == "stop":
            runs = [eliminate(x.rows, fixed(order), True, limit) for order in permutations(range(len(x.rows[0][0])))]
            print(f"{x.name} {'open' if x.open else 'answered'}, {show(x.runs[limit, BOTH])}; the old order {show(x.runs[limit, SCAN])}: {dict(Counter(r.kind for r in runs))}, "
                  f"fewest combinations {min((r.work[0] for r in runs if r.kind != 'stop'), default=None)}")


def main() -> None:
    where = Path(sys.argv[1])
    lines, kinds = read(where)
    print("what the finder says before an elimination:", dict(sorted(kinds.items())))
    compare(lines)
    for limit in LIMITS:
        report(lines, limit)
    named(lines)
    for limit in LIMITS:
        every_order(lines, limit)
    outcomes = ["\t".join([x.name, "open" if x.open else "answered", str(limit), *(show(x.runs[limit, w]) for w in WAYS)])
                for limit in LIMITS for x in lines if len({(x.runs[limit, w].ending, str(x.runs[limit, w].vector)) for w in WAYS}) > 1]
    record = HERE / "outcomes.tsv"
    if "--write" in sys.argv:
        record.write_text("\n".join(outcomes) + "\n")
    assert record.read_text().splitlines() == outcomes, "the outcomes are not those of outcomes.tsv"
    print(f"\nthe {len(outcomes)} systems and limits on which the four ways differ are those of outcomes.tsv")


if __name__ == "__main__":
    main()
