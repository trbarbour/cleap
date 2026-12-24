#!/usr/bin/env python3
"""Step M22: checks the runs of `run.sh` against an elimination written apart from the Lean one, and prints the counts.

    summary.py DIR [--write]

The elimination here has its own code and its own arithmetic. For each run it must make the same decisions with the same counts, use the same
work, end the same way and find the same vector; and each vector is checked against the rows as they were drawn. `changed.tsv` beside this file
has every system whose ending depends on the order or the budget: a run must agree with it, `--write` makes it anew. No package is needed."""
from __future__ import annotations

import ast
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path
from typing import Callable, Iterable

HERE = Path(__file__).resolve().parent
SIZE = 10**9
Guard = tuple[list[int], int]
RUNS = [("old", 200), ("fewest", 200), ("old", 500), ("fewest", 500), ("old", 5000), ("fewest", 5000)]


@dataclass(frozen=True)
class Run:
    ending: str
    vector: list[int] | None
    work: tuple[int, int, int]
    marks: list[tuple[int, ...]]
    time: int
    fixed: int

    @property
    def kind(self) -> str:
        return self.ending.split(":")[0]


@dataclass(frozen=True)
class Line:
    name: str
    request: str
    kind: str
    open: bool
    runs: list[Run | None]
    rows: list[Guard]

    @property
    def group(self) -> str:
        return "E" if self.name[0] == "E" else "A-C any" if self.request == "any" else "A-C value"

    def run(self, order: str, limit: int) -> Run:
        run = self.runs[RUNS.index((order, limit))]
        assert run is not None
        return run


def read(where: Path, pattern: str) -> tuple[list[Line], Counter]:
    out, kinds = [], Counter()
    for path in sorted(where.glob(pattern)):
        for text in path.open():
            f = text.rstrip("\n").split("\t")
            kinds["E" if f[0][0] == "E" else "A-C any" if f[1] == "any" else "A-C value", f[2]] += 1
            if len(f) == 3:
                continue
            assert len(f) == 5 + 6 * len(RUNS), f
            runs = [None if f[i] == "-" else Run(f[i], None if f[i + 1] == "-" else ast.literal_eval(f[i + 1]),
                    tuple(map(int, f[i + 2].split("/"))), [tuple(map(int, m.split(":"))) for m in f[i + 3].split()], int(f[i + 4]), int(f[i + 5]))
                    for i in range(4, 4 + 6 * len(RUNS), 6)]
            out.append(Line(f[0], f[1], f[2], f[3] == "open", runs, ast.literal_eval(f[-1])))
    return out, kinds


def complete(where: Path) -> None:
    """Every process ended well, and every system of every set has its one line. `peak.py` records a failure but doesn't pass it on."""
    log = (where / "peak.log").read_text().splitlines()
    failed = [entry for entry in log if entry.split("\t")[1:2] != ["exit 0"]]
    assert not failed, f"these processes failed: {failed}"

    def drawn(pattern: str, fields: int) -> list[tuple[str, ...]]:
        return sorted(tuple(text.rstrip("\n").split("\t")[:fields]) for path in where.glob(pattern) for text in path.open())

    sizes = {"A": 20000, "B": 20000, "C": 10000, "E": 10000}
    requests = [tuple(text.rstrip("\n").split("\t")[:2]) for text in (HERE.parent / "m15" / "residual.tsv").open()]
    for pattern, fields, expected in (("guards.*.out", 1, [(f"{s}:{i}",) for s, size in sizes.items() for i in range(size)]),
                                      ("values.out", 2, requests), ("alone.out", 1, [("E:197",), ("E:338",), ("E:341",)])):
        found = drawn(pattern, fields)
        assert found == sorted(expected), f"{pattern}: {len(found)} systems, not the {len(expected)} expected"
    print(f"all {len(log)} processes ended well; {sum(sizes.values())} systems and {len(requests)} requests for a value are there")


# The independent elimination. A row is its coefficients, its constant and its multipliers, in one list.

def refutes(rows: list[Guard], ls: list[int]) -> bool:
    """The check of the rule, on the rows as they were drawn: no negative multiplier, no negative coefficient in the sum, a constant over zero."""
    return (len(ls) == len(rows) and min(ls) >= 0 and sum(l * k for l, (_, k) in zip(ls, rows)) > 0
            and all(sum(l * cs[j] for l, (cs, _) in zip(ls, rows)) >= 0 for j in range(len(rows[0][0]))))


def needs(table: list[list[int]], j: int) -> tuple[int, int]:
    """The combinations that a step on `j` makes and the rows that it leaves."""
    up = sum(r[j] > 0 for r in table)
    down = sum(r[j] < 0 for r in table)
    return up * down, len(table) - up - down + up * down


def eliminate(rows: list[Guard], choose: Callable[[list[list[int]], list[int]], int], limit: int) -> tuple[str, list[int] | None, tuple, list[tuple]]:
    n, m = len(rows[0][0]), len(rows)
    table = [[*cs, k, *(int(i == g) for g in range(m))] for i, (cs, k) in enumerate(rows)]
    table += [[*(-int(i == j) for i in range(n)), 0, *[0] * m] for j in range(n)]
    left, combos, most, size, marks = list(range(n)), 0, len(table), max(abs(x) for r in table for x in r), []
    if most > limit:
        return f"stop:rows:-:{most}", None, (0, 0, 0), marks
    while left:
        j = choose(table, left)
        # the choice of the Lean program reads each coefficient three times: is it zero, positive, negative
        before, looks = len(table), 3 * len(left) * len(table) if len(left) > 1 else 0
        if len(left) == 1:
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
        new, after = needs(table, j)
        marks.append((j, len(left), before, new, after, looks))
        if combos + new > limit:
            return f"stop:combos:{j}:{combos + new}", None, (combos, most, size), marks
        if after > limit:
            return f"stop:rows:{j}:{after}", None, (combos, most, size), marks
        table = [r for r in table if r[j] == 0] + [[-q[j] * x + p[j] * y for x, y in zip(p, q)] for p in table if p[j] > 0 for q in table if q[j] < 0]
        combos += new
        top = max((abs(x) for r in table for x in r), default=0)
        if top > SIZE:
            return f"stop:size:{j}:{top}", None, (combos, most, size), marks
        most, size = max(most, after), max(size, top)
        left.remove(j)
    found = next((r[n + 1:] for r in table if r[n] > 0), None)
    return ("miss" if found is None else "sum"), found, (combos, most, size), marks


def old(_: list[list[int]], left: list[int]) -> int:
    return left[0]


def fewest(table: list[list[int]], left: list[int]) -> int:
    return min(left, key=lambda j: needs(table, j)[1])  # the first of the least


def fixed(order: Iterable[int]) -> Callable[[list[list[int]], list[int]], int]:
    turns = iter(order)
    return lambda _, __: next(turns)


def compare(lines: list[Line]) -> None:
    count = steps = 0
    for line in lines:
        for (order, limit), run in zip(RUNS, line.runs):
            if run is None:
                continue
            got = eliminate(line.rows, old if order == "old" else fewest, limit)
            assert got == (run.ending, run.vector, run.work, run.marks), (line.name, order, limit, got, run)
            assert run.vector is None or refutes(line.rows, run.vector)
            assert run.work[0] <= limit and run.work[1] <= limit and run.work[2] <= SIZE
            assert sum(m[3] for m in run.marks[:len(run.marks) - (run.kind == "stop")]) == run.work[0] or run.ending.startswith("stop:size")
            count += 1
            steps += len(run.marks)
    print(f"{count} runs with {steps} steps are the same as the independent ones; every vector passes the check on the rows")


def middle(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, in all {sum(xs)}" if xs else "none"


def names(lines: Iterable[Line]) -> str:
    return " ".join(line.name if line.request == "any" else f"{line.name}@{line.request}" for line in lines) or "none"


def report(lines: list[Line], limit: int) -> None:
    print(f"\n== limit {limit}")
    for group in ("A-C any", "A-C value", "E"):
        for only_open in ((False, True) if group != "A-C value" else (True,)):
            some = [x for x in lines if x.group == group and (x.open or not only_open)]
            print(f"{group}, {'open after the table' if only_open else 'all that the pairs leave'}: {len(some)}")
            pairs = Counter((x.run("old", limit).kind, x.run("fewest", limit).kind) for x in some)
            print("  old order | fewest: " + ", ".join(f"{a} | {b} {k}" for (a, b), k in sorted(pairs.items())))
            assert not {("sum", "miss"), ("miss", "sum")} & set(pairs)
        some = [x for x in lines if x.group == group]
        for order in ("old", "fewest"):
            runs = [x.run(order, limit) for x in some]
            print(f"  {order}: combinations {middle([r.work[0] for r in runs])}; stops by {dict(Counter(r.ending.split(':')[1] for r in runs if r.kind == 'stop'))}; "
                  f"coefficients read to choose {middle([sum(m[5] for m in r.marks) for r in runs]) if order == 'fewest' else 0}")
            print(f"  {order}: microseconds {middle([r.time for r in runs])}; the same steps without choosing {middle([r.fixed for r in runs])}")
        ended = [x for x in some if x.run("old", limit).kind != "stop" != x.run("fewest", limit).kind]
        more = sorted(ended, key=lambda x: x.run("old", limit).work[0] - x.run("fewest", limit).work[0])
        gain = [x.run("fewest", limit).work[0] - x.run("old", limit).work[0] for x in ended]
        print(f"  both end {len(ended)}: with fewest fewer combinations {sum(g < 0 for g in gain)}, the same {sum(g == 0 for g in gain)}, more {sum(g > 0 for g in gain)}; "
              "most more: " + ", ".join(f"{x.name}{'' if x.request == 'any' else '@' + x.request} {x.run('old', limit).work[0]} to {x.run('fewest', limit).work[0]}" for x in more[:3]))
        both = [x for x in ended if x.run("old", limit).vector]
        print(f"  both have a sum {len(both)}: other multipliers {sum(x.run('old', limit).vector != x.run('fewest', limit).vector for x in both)}")
        # the old order first, the other where it stops; and the other way round
        for a, b in (("old", "fewest"), ("fewest", "old")):
            spent = [x.run(a, limit).work[0] + (x.run(b, limit).work[0] if x.run(a, limit).kind == "stop" else 0) for x in some]
            left = [x for x in some if x.run(a, limit).kind == "stop" == x.run(b, limit).kind]
            print(f"  {a}, then {b} where it stops: combinations {middle(spent)}; second attempts {sum(x.run(a, limit).kind == 'stop' for x in some)}; still stopped {len(left)}, open {sum(x.open for x in left)}")
    e = [x for x in lines if x.group == "E"]
    for what, a, b in (("newly a sum", "stop", "sum"), ("newly ended without one", "stop", "miss"), ("newly stopped", None, "stop")):
        for only_open in (True, False):
            print(f"E, {what}, {'open' if only_open else 'answered by the table anyway'}: "
                  + names(x for x in e if x.open == only_open and x.run("fewest", limit).kind == b
                          and (x.run("old", limit).kind == a if a else x.run("old", limit).kind != "stop")))


def any_order(lines: list[Line]) -> None:
    """For what neither order ends at 500: whether some fixed order does."""
    print("\n== neither order ends at 500; combinations that each needs, old and fewest, up to 5000; the least of all orders if it is at most 500")
    for x in lines:
        if x.runs[4] is None:
            continue
        best = min((r[2][0], order, r[0]) for order in permutations(range(len(x.rows[0][0])))
                   for r in [eliminate(x.rows, fixed(order), 500)] if not r[0].startswith("stop")) if any(
            not eliminate(x.rows, fixed(o), 500)[0].startswith("stop") for o in permutations(range(len(x.rows[0][0])))) else None
        a, b = x.run("old", 5000), x.run("fewest", 5000)
        print(f"  {x.name} {'open' if x.open else 'answered'}: {a.ending} {a.work[0]} | {b.ending} {b.work[0]} | {best or 'none'}")


def main() -> None:
    where = Path(sys.argv[1])
    complete(where)
    lines, kinds = read(where, "guards.*.out")
    values, k = read(where, "values.out")
    lines += values
    kinds += k
    print("what the pairs leave:", dict(sorted(kinds.items())))
    alone, _ = read(where, "alone.out")
    compare(lines + alone)
    for limit in (200, 500):
        report(lines, limit)
    any_order(lines)
    print("\n== the named systems, whatever the pairs say")
    for x in alone:
        print(f"  {x.name} {x.kind}: " + "; ".join(f"{o} at {l}: {r.ending} {'/'.join(map(str, r.work))}" for (o, l), r in zip(RUNS, x.runs) if r))
    changed = ["\t".join([x.name, x.request, "open" if x.open else "answered", *(f"{r.ending} {r.work[0]}" for r in x.runs[:4])])
               for x in lines if len({r.kind for r in x.runs[:4]}) > 1 or x.runs[0].kind == "stop"]
    record = HERE / "changed.tsv"
    if "--write" in sys.argv:
        record.write_text("\n".join(changed) + "\n")
    assert record.read_text().splitlines() == changed, "the outcomes are not those of changed.tsv"
    print(f"\nthe {len(changed)} systems whose ending depends on the order or the limit are those of changed.tsv")


if __name__ == "__main__":
    main()
