#!/usr/bin/env python3
"""Step REP140: tables for four fields with three extra lists, for Cleap/Tests/REP140Seven.lean.

A table has each required list once, and once more for each of the three lists. The tails are found by a SAT solver
(python-sat). No tail but the empty one can be left out. Nothing relies on this program: Lean checks the tables.

    python3 scripts/rep140/tables.py
"""
import itertools
from collections import Counter

from pysat.solvers import Cadical153

FIELDS = 4
WORDS = [w for k in range(FIELDS + 1) for w in itertools.permutations(range(FIELDS), k)]


def without(m, w):
    return tuple(x for x in w if x != m)


def table(extra):
    """The tails, or None. The lists of `extra` that aren't empty are no tails."""
    number = {w: i + 1 for i, w in enumerate(WORDS)}
    solver, by = Cadical153(), {}
    for w in WORDS:
        for m in range(FIELDS):
            by.setdefault((m, without(m, w)), []).append(number[w])
    for (m, u), tails in by.items():
        times = 1 + sum(without(m, r) == u for r in extra)
        if len(tails) < times:
            return None
        for some in itertools.combinations(tails, len(tails) - times + 1):
            solver.add_clause(list(some))
        for some in itertools.combinations(tails, times + 1):
            solver.add_clause([-x for x in some])
    solver.add_clause([number[()]])
    for r in extra:
        if r:
            solver.add_clause([-number[r]])
    if not solver.solve():
        return None
    model = solver.get_model()
    return [w for w in WORDS if model[number[w] - 1] > 0]


def firm(tails):
    times = Counter((m, without(m, w)) for w in tails for m in range(FIELDS))
    return all(any(times[m, without(m, w)] == 1 for m in range(FIELDS)) for w in tails if w)


if __name__ == "__main__":
    for extra in ([(1, 0, 3), (3, 2, 1, 0), (3, 1, 2)], [(0, 1), (2, 1, 0), ()], [(0, 1, 2, 3), (0, 1, 2, 3), ()]):
        tails = table(extra)
        assert tails and len(tails) == 19 and firm(tails), extra
        print(extra, ", ".join("".join(str(x + 1) for x in w) or "0" for w in tails))
