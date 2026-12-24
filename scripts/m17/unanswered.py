#!/usr/bin/env python3
"""Step M17: what stays open, and whether a sum exists for it. Needs the package z3-solver, which the repository doesn't have.

    unanswered.py DIR

For each open request of `outcomes.tsv` it asks Z3 for a solution in fractions, and checks that by exact arithmetic here: where there is one, no
sum of the rows refutes them. Where there is none it asks for multipliers, and checks those too. A solution in whole numbers is a result that no
search found."""
import ast
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

import z3

from summary import HERE, Row, lines, refutes


def solution(rows: list[Row], whole: bool) -> list[Fraction] | None:
    xs = [(z3.Int if whole else z3.Real)(f"x{j}") for j in range(len(rows[0][0]))]
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(*[x >= 0 for x in xs], *[z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in rows])
    reply = s.check()
    assert reply != z3.unknown, "Z3 ran out of time: raise the limit"
    if reply == z3.unsat:
        return None
    m = s.model()
    out = [Fraction(str(m.eval(x, True))) for x in xs]
    assert min(out) >= 0 and all(sum(c * x for c, x in zip(cs, out)) + k <= 0 for cs, k in rows)
    return out


def multipliers(rows: list[Row]) -> list[int] | None:
    ls = [z3.Int(f"l{i}") for i in range(len(rows))]
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(*[l >= 0 for l in ls], z3.Sum([l * k for l, (_, k) in zip(ls, rows)]) > 0,
          *[z3.Sum([l * cs[j] for l, (cs, _) in zip(ls, rows)]) >= 0 for j in range(len(rows[0][0]))])
    return [s.model().eval(l, True).as_long() for l in ls] if s.check() == z3.sat else None


def main() -> None:
    where = Path(sys.argv[1])
    texts = {f[0]: ast.literal_eval(f[-1]) for f in [*lines(where, "value.*.out"), *lines(where, "any.*.out")] if f[0] != "#" and f[1] != "pair only"}
    found: Counter = Counter()
    for f in (line.rstrip("\n").split("\t") for line in (HERE / "outcomes.tsv").open()):
        if f[2] != "open":
            continue
        guards: list[Row] = texts[f[0]]
        unit = [1] + [0] * (len(guards[0][0]) - 1)
        rows = guards if f[1] == "any" else [*guards, (unit, -int(f[1])), ([-c for c in unit], int(f[1]))]
        if solution(rows, True):
            what = "a result; no sum exists"
        elif solution(rows, False):
            what = "a solution in fractions only; no sum exists"
        else:
            ls = multipliers(rows)
            assert ls is not None and refutes(guards, ls, f[1])
            what = "a sum exists"
            print(f"  {f[0]} {f[1]} {f[3]} {ls}")
        found["E" if f[0][0] == "E" else "A-C", "any" if f[1] == "any" else "value", f[3].split(":")[0], what] += 1
    for key, k in sorted(found.items()):
        print(f"{k:6}  {' | '.join(key)}")


main()
