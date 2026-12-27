#!/usr/bin/env python3
"""Step REP100: tables for five fields with two tails too many, one for each of the cases that are left. Without Lean.

A table has the surplus p, q if, without any field m, each list over the other fields is there once, and p and q without m
once more. `check` tests this by counting. With `--find` a SAT solver (python-sat) searches for such tables again, and may find others.
"""
import sys
from collections import Counter
from itertools import permutations

FIELDS = "01234"
WORDS = ["".join(p) for k in range(6) for p in permutations(FIELDS, k)]

# Both lists are absent, and they differ or are the same; one is the empty tail and the other is absent.
TABLES = {
    ("210", "012"):
        "- 10 12 13 14 20 30 32 40 42 43 021 023 024 031 034 041 102 201 231 234 241 341 0132 0142 1043 1203 1240 "
        "1324 1340 2043 2104 2130 2143 3012 3014 3042 3142 3210 3240 4012 4013 4032 4123 4210 4230 4310 4321 01243 "
        "02341 03214 04213 04312 10342 12304 14023 14320 20134 23140 24103 24301 31024 32041 34021 34120 41302 42031",
    ("01234", "01234"):
        "- 01 03 13 20 21 23 24 40 41 43 042 102 104 142 302 304 310 312 314 342 0123 0134 0214 0234 0321 0431 1234 "
        "1240 1320 1430 2041 2043 2103 2143 2301 3240 3241 3401 4012 4032 4103 4132 4210 4230 4231 01243 01324 02341 "
        "03142 04123 10234 10432 12304 13402 14203 20134 23140 24031 24130 30124 30421 32104 34120 40213 43102 43201",
    ("", "01234"):
        "- 0 1 2 3 4 031 032 041 042 102 130 132 140 142 201 230 231 240 241 304 314 324 403 413 423 0124 0134 0213 "
        "0243 1043 1203 1243 2034 2104 2134 3012 3210 3401 3402 3412 4021 4120 4310 4320 4321 01324 01423 02314 03421 "
        "04312 10234 12304 13420 14302 20413 21403 23410 24301 30241 31042 31240 32014 40123 41032 42031 42130",
}


def surplus(table, p, q):
    for m in FIELDS:
        want = Counter(w for w in WORDS if m not in w) + Counter([p.replace(m, ""), q.replace(m, "")])
        if Counter(w.replace(m, "") for w in table) != want:
            return False
    return True


def passes(table):
    return "" in table and all({w for w in WORDS if m not in w} <= {w.replace(m, "") for w in table} for m in FIELDS)


def check(p, q, table):
    assert len(table) == len(set(table)) == 67 and surplus(table, p, q) and passes(table)
    assert q not in table and (p == "" or p not in table)
    free = [v for v in table if passes([w for w in table if w != v])]
    print(f"surplus {p or 'empty'}, {q}: 67 tails, right; tails that can be left out: {len(free)}")
    assert not free


def find(p, q):
    from pysat.card import CardEnc
    from pysat.solvers import Cadical153
    var = {w: i + 1 for i, w in enumerate(WORDS)}
    solver, top = Cadical153(), len(WORDS)
    solver.add_clause([var[""]])
    solver.add_clause([-var[q]])
    if p:
        solver.add_clause([-var[p]])
    for m in FIELDS:
        for u in (w for w in WORDS if m not in w):
            lits = [var[w] for w in WORDS if w.replace(m, "") == u]
            bound = 1 + [p.replace(m, ""), q.replace(m, "")].count(u)
            if bound > len(lits):
                return None
            enc = CardEnc.equals(lits, bound, top_id=top)
            top = max(top, enc.nv)
            solver.append_formula(enc.clauses)
    return [w for w in WORDS if var[w] in set(solver.get_model())] if solver.solve() else None


if __name__ == "__main__":
    if "--find" in sys.argv:
        for p, q in TABLES:
            print(repr(p), repr(q), " ".join(w or "-" for w in find(p, q)), flush=True)
    else:
        for (p, q), text in TABLES.items():
            check(p, q, ["" if w == "-" else w for w in text.split()])
