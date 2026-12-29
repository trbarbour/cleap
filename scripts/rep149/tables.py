#!/usr/bin/env python3
"""Step REP149: what a SAT solver says about extra lists that Lean's certificates leave open. Nothing in Lean relies on it.

    python3 scripts/rep149/tables.py          # six fields: the empty list and one absent list, for each length, some minutes
    python3 scripts/rep149/tables.py --twice  # a table for six fields whose extra lists are empty, 0123 and 0123, a second

A table for n fields has some words without repetitions. For each field m and each word u without m, as many of its words give
u when m is erased as there are extra lists that do, and one more. The extra lists that aren't empty are no words of the
table, and the empty word is one.

It needs python-sat (pip install python-sat).
"""
import sys
import time
from itertools import permutations

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153


def without(m, w):
    return tuple(x for x in w if x != m)


def find(n, extra):
    """A table with these extra lists, or None. The second number says how often the solver had to go back."""
    words = [w for k in range(n + 1) for w in permutations(range(n), k)]
    number = {w: i + 1 for i, w in enumerate(words)}
    serve = {}
    for w in words:
        for m in range(n):
            serve.setdefault((m, without(m, w)), []).append(number[w])
    solver, top = Cadical153(), len(words)
    for (m, u), servers in serve.items():
        k = 1 + sum(without(m, r) == u for r in extra)
        if k > len(servers):
            return None, 0
        clauses = CardEnc.equals(servers, k, top_id=top, encoding=EncType.seqcounter if k > 1 else EncType.pairwise)
        top = max(top, clauses.nv)
        solver.append_formula(clauses.clauses)
    solver.add_clause([number[()]])
    for r in extra:
        if r:
            solver.add_clause([-number[r]])
    found = [w for w in words if solver.get_model()[number[w] - 1] > 0] if solver.solve() else None
    return found, solver.accum_stats()["conflicts"]


def check(n, words, extra):
    """The definition, without the solver."""
    counts = {}
    for w in words + extra:
        assert len(set(w)) == len(w) and set(w) <= set(range(n))
    for m in range(n):
        for w in words:
            counts[(m, without(m, w))] = counts.get((m, without(m, w)), 0) + 1
        for k in range(n):
            for u in permutations([x for x in range(n) if x != m], k):
                assert counts.get((m, u), 0) == 1 + sum(without(m, r) == u for r in extra), (m, u)
    assert () in words and len(set(words)) == len(words) and not any(r and r in words for r in extra)


if "--twice" in sys.argv:
    P = (0, 1, 2, 3)
    table, _ = find(6, [(), P, P])
    check(6, table, [(), P, P])
    print(len(table), "words, the fields as 1 to 6:")
    print(" ".join("".join(str(x + 1) for x in w) or "0" for w in table))
else:
    for n, k in [(5, 5)] + [(6, k) for k in range(1, 7)]:
        start = time.time()
        p = tuple(range(k))
        table, steps = find(n, [p, ()])
        if table:
            check(n, table, [p, ()])
        print(f"{n} fields, the empty list and one of {k}: {'possible' if table else 'no table'}, {steps} conflicts,"
              f" {time.time() - start:.0f} s", flush=True)
