#!/usr/bin/env python3
"""Step M24: checks the runs of `run.sh` against an elimination written apart from the Lean one, and prints the counts.

    summary.py DIR [--write]

The elimination here has its own code and its own arithmetic. Each run must end the same way with the same work and the same vector, and each
vector is checked against the rows as they were drawn. `outcomes.tsv` beside this file has every system on which some way of looking
differs from the old elimination: a run must agree with it, `--write` makes it anew. No package is needed."""
from __future__ import annotations

import ast
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = 10**9
LIMITS = (200, 500)
COUNT = 10000
Guard = tuple[list[int], int]


@dataclass(frozen=True)
class Way:
    """The test (`None`: no scan), how many scans are left out, and whether a candidate is only remembered."""
    test: str | None
    skip: int
    held: bool


OLD, ZEROS, NONNEG, FINDER, HELD_ZEROS, HELD = WAYS = (Way(None, 0, False), Way("zeros", 0, False), Way("nonneg", 0, False), Way("nonneg", 2, False),
                                                      Way("zeros", 0, True), Way("nonneg", 2, True))
NAMES = {OLD: "old", ZEROS: "at once, no unknown left", NONNEG: "at once, no negative coefficient, all scans", FINDER: "at once, no negative coefficient",
         HELD_ZEROS: "remembered, no unknown left", HELD: "remembered, no negative coefficient"}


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
    order: list[int]


def run_of(f: list[str]) -> Run:
    a, b, c = map(int, f[2].split("/"))
    return Run(f[0], None if f[1] == "-" else ast.literal_eval(f[1]), (a, b, c), int(f[3]) if len(f) > 3 else 0)


def read(where: Path) -> tuple[list[Line], list[Line], Counter]:
    """The systems that reach the elimination, the two in every order, and what the finder said of the others."""
    log = (where / "peak.log").read_text().splitlines()
    failed = [entry for entry in log if entry.split("\t")[1:2] != ["exit 0"]]
    assert not failed and len(log) == 6, f"processes failed or are missing: {failed or log}"
    keys = [(k, w) for k in LIMITS for w in WAYS]
    lines, kinds, names = [], Counter(), []
    for path in where.glob("guards.*.out"):
        for text in path.open():
            f = text.rstrip("\n").split("\t")
            names.append(f[0])
            kinds[f[1]] += 1
            if f[1] in ("pair", "two"):
                continue
            assert len(f) == 3 + 4 * len(keys), f
            rows = ast.literal_eval(f[-1])
            lines.append(Line(f[0], f[1] == "open", {key: run_of(f[2 + 4 * i:6 + 4 * i]) for i, key in enumerate(keys)}, rows, list(range(len(rows[0][0])))))
    assert sorted(names) == sorted(f"E:{i}" for i in range(COUNT)), f"{len(names)} systems, not the {COUNT} expected"
    lines.sort(key=lambda x: int(x.name[2:]))
    orders = []
    for path in sorted(where.glob("orders.*.out")):
        some = []
        for text in path.open():
            f = text.rstrip("\n").split("\t")
            assert len(f) == 3 + 3 * len(keys), f
            some.append(Line(f[0], True, {key: run_of(f[2 + 3 * i:5 + 3 * i]) for i, key in enumerate(keys)}, ast.literal_eval(f[-1]), ast.literal_eval(f[1])))
        assert sorted(tuple(x.order) for x in some) == sorted(permutations(range(len(some[0].rows[0][0]))))
        orders += some
    return lines, orders, kinds


# The independent elimination. A row is its coefficients, its constant and its multipliers, in one list.

def refutes(rows: list[Guard], ls: list[int]) -> bool:
    """The check of the rule, on the rows as they were drawn: no negative multiplier, no negative coefficient in the sum, a constant over zero."""
    return (len(ls) == len(rows) and min(ls) >= 0 and sum(l * k for l, (_, k) in zip(ls, rows)) > 0
            and all(sum(l * cs[j] for l, (cs, _) in zip(ls, rows)) >= 0 for j in range(len(rows[0][0]))))


def eliminate(rows: list[Guard], order: list[int], way: Way, limit: int) -> Run:
    n, m = len(rows[0][0]), len(rows)
    table = [[*cs, k, *(int(i == g) for g in range(m))] for i, (cs, k) in enumerate(rows)]
    table += [[*(-int(i == j) for i in range(n)), 0, *[0] * m] for j in range(n)]
    combos, most, size, kept = 0, len(table), max(abs(x) for r in table for x in r), None
    assert most <= limit
    for at, j in enumerate(order):
        # every row with a positive constant is asked of the guards themselves, whatever the way: the test must decide it
        for r in table:
            if r[n] > 0:
                assert refutes(rows, r[n + 1:]) == (min(r[:n]) >= 0), (rows, order, r)
        if way.test and at >= way.skip and kept is None:
            kept = next((r[n + 1:] for r in table if r[n] > 0 and (min(r[:n]) >= 0 if way.test == "nonneg" else not any(r[:n]))), None)
            if kept is not None and not way.held:
                return Run("sum", kept, (combos, most, size))
        if at == n - 1:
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
        new = len(up) * len(down)
        after = len(table) - len(up) - len(down) + new
        stop = f"stop:combos:{j}:{combos + new}" if combos + new > limit else f"stop:rows:{j}:{after}" if after > limit else None
        if stop is None:
            table = [r for r in table if r[j] == 0] + [[-q[j] * x + p[j] * y for x, y in zip(p, q)] for p in up for q in down]
            combos += new
            top = max((abs(x) for r in table for x in r), default=0)
            stop = f"stop:size:{j}:{top}" if top > SIZE else None
        if stop is not None:
            return Run(stop, None, (combos, most, size)) if kept is None else Run("sum", kept, (combos, most, size))
        most, size = max(most, after), max(size, top)
    found = next((r[n + 1:] for r in table if r[n] > 0), None)
    return Run("miss" if found is None else "sum", found, (combos, most, size))


def compare(lines: list[Line]) -> None:
    count = 0
    for line in lines:
        for (limit, way), run in line.runs.items():
            got = eliminate(line.rows, line.order, way, limit)
            assert (got.ending, got.vector, got.work) == (run.ending, run.vector, run.work), (line.name, line.order, limit, way, got, run)
            assert run.vector is None or refutes(line.rows, run.vector)
            assert max(run.work[:2]) <= limit and run.work[2] <= SIZE
            count += 1
    print(f"{count} runs are the same as the independent ones; every vector passes the check on the rows, and the test on a row always decides that check")


def middle(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, in all {sum(xs)}" if xs else "none"


def names(lines: list[Line]) -> str:
    return f"{len(lines)}: " + (" ".join(line.name[2:] for line in lines) or "none")


def report(lines: list[Line], limit: int) -> None:
    print(f"\n== limit {limit}")
    for only_open in (True, False):
        some = [x for x in lines if x.open or not only_open]
        print(f"E, {'open after the table' if only_open else 'all that the pairs leave'}: {len(some)}")
        for way in WAYS:
            pairs = Counter((x.runs[limit, OLD].kind, x.runs[limit, way].kind) for x in some)
            print(f"  {NAMES[way]}: " + ", ".join(f"{a} | {b} {k}" for (a, b), k in sorted(pairs.items())))
            assert set(pairs) <= {("sum", "sum"), ("miss", "miss"), ("stop", "stop"), ("stop", "sum")}
    for x in lines:
        old, now, held = (x.runs[limit, w] for w in (OLD, FINDER, HELD))
        assert now.kind == held.kind and x.runs[limit, NONNEG].ending == now.ending
        assert (held.ending, held.vector) == (old.ending, old.vector) or old.kind == "stop"
        assert held.work == old.work and all(a <= b for a, b in zip(now.work, old.work))
    for kind in ("sum", "miss", "stop"):
        some = [x for x in lines if x.runs[limit, OLD].kind == kind]
        print(f"where the old elimination says {kind}: {len(some)}")
        for way in WAYS:
            print(f"  {NAMES[way]}: combinations {middle([x.runs[limit, way].work[0] for x in some])}; microseconds {middle([x.runs[limit, way].time for x in some])}")
    for way in (ZEROS, FINDER):
        sums = [x for x in lines if x.runs[limit, OLD].kind == "sum"]
        print(f"{NAMES[way]}: of {len(sums)} old sums fewer combinations {sum(x.runs[limit, way].work[0] < x.runs[limit, OLD].work[0] for x in sums)}, "
              f"other multipliers {sum(x.runs[limit, way].vector != x.runs[limit, OLD].vector for x in sums)}; "
              f"of the {sum(x.open for x in sums)} open ones {sum(x.open and x.runs[limit, way].vector != x.runs[limit, OLD].vector for x in sums)}")
        for only_open in (True, False):
            print(f"  new sums, {'open' if only_open else 'answered by the table anyway'}, "
                  + names([x for x in lines if x.open == only_open and x.runs[limit, OLD].kind == "stop" and x.runs[limit, way].kind == "sum"]))
        # what a vector costs its reader: its largest multiplier
        both = [(max(x.runs[limit, OLD].vector or [0]), max(x.runs[limit, way].vector or [0])) for x in sums]
        print(f"  largest multiplier: old {middle([a for a, _ in both])}; now {middle([b for _, b in both])}; smaller {sum(b < a for a, b in both)}, larger {sum(b > a for a, b in both)}")


def in_every_order(lines: list[Line]) -> None:
    print("\n== E:690 and E:3288 in every order of the unknowns")
    vectors = {"E:690": [0, 2, 4, 0, 0, 4, 0], "E:3288": [0, 0, 0, 2, 0, 6, 4]}
    for name, vector in vectors.items():
        some = [x for x in lines if x.name == name]
        half = [x // 2 for x in vector]
        assert refutes(some[0].rows, vector) and refutes(some[0].rows, half)
        print(f"{name}: the review's vector {vector} and its half {half} pass")
        for limit in LIMITS:
            for way in (OLD, ZEROS, FINDER):
                runs = [x.runs[limit, way] for x in some]
                sums = [r for r in runs if r.kind == "sum"]
                print(f"  {limit}, {NAMES[way]}: {dict(Counter(r.kind for r in runs))}; combinations of the sums {middle([r.work[0] for r in sums])}; "
                      f"the review's vector {sum(r.vector == vector for r in sums)}, its half {sum(r.vector == half for r in sums)}")


def show(r: Run) -> str:
    return f"{r.ending} {r.work[0]}" + (f" {r.vector}".replace(", ", ",") if r.vector else "")


def main() -> None:
    where = Path(sys.argv[1])
    lines, orders, kinds = read(where)
    print("what the finder says before an elimination:", dict(sorted(kinds.items())))
    compare(lines + orders)
    for limit in LIMITS:
        report(lines, limit)
    in_every_order(orders)
    outcomes = []
    for limit in LIMITS:
        for x in lines:
            old, zeros, now = (x.runs[limit, w] for w in (OLD, ZEROS, FINDER))
            if any((r.ending, r.vector) != (old.ending, old.vector) for r in (zeros, now)):
                outcomes.append("\t".join([x.name, "open" if x.open else "answered", str(limit), show(old), show(zeros), show(now)]))
    record = HERE / "outcomes.tsv"
    if "--write" in sys.argv:
        record.write_text("\n".join(outcomes) + "\n")
    assert record.read_text().splitlines() == outcomes, "the outcomes are not those of outcomes.tsv"
    print(f"\nthe {len(outcomes)} replies that differ from the old ones are those of outcomes.tsv")


if __name__ == "__main__":
    main()
