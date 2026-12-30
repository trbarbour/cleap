#!/usr/bin/env python3
"""Step REP175: small tables with four extra lists, by a SAT solver. Without Lean, and written from the definitions.

    python3 scripts/rep175/tables.py      # the tables of Cleap/Tests/REP175Four.lean, seconds

A table for n fields has some words without repetitions, each once, and the empty word. For each field m and each word u without m,
as many of its words give u when m is erased as there are extra lists that do, and one more. The extra lists that aren't empty are
no words of the table. It needs python-sat (pip install python-sat). Nothing in Lean relies on it.
"""
from itertools import combinations_with_replacement, permutations

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153


def words(n):
    return [w for k in range(n + 1) for w in permutations(range(n), k)]


def table(n, extra):
    """A table with these extra lists, or None."""
    ws = words(n)
    var = {w: i + 1 for i, w in enumerate(ws)}
    top, clauses = len(ws), [[var[()]]] + [[-var[r]] for r in extra if r]
    for m in range(n):
        groups = {}
        for w in ws:
            groups.setdefault(tuple(x for x in w if x != m), []).append(var[w])
        for u, group in groups.items():
            count = 1 + sum(tuple(x for x in r if x != m) == u for r in extra)
            if count > len(group):
                return None
            enc = CardEnc.equals(lits=group, bound=count, top_id=top, encoding=EncType.seqcounter)
            top = max(top, enc.nv)
            clauses += enc.clauses
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
        return [w for w in ws if var[w] in model]


def show(w):
    return "".join(str(x + 1) for x in w) or "0"


def first(n, choices):
    for extra in choices:
        ws = table(n, extra)
        if ws:
            print(n, "fields, extra lists", " ".join(map(show, extra)))
            print("  " + ", ".join(map(show, ws)))
            return
    print(n, "fields: none")


if __name__ == "__main__":
    first(3, (((), a, b, c) for a, b, c in combinations_with_replacement([w for w in words(3) if len(w) > 1], 3)))
    first(4, combinations_with_replacement([w for w in words(4) if len(w) == 4], 4))
    # Four full lists: then each face is tight.
    first(5, ((tuple(range(5)),) + r for r in combinations_with_replacement([w for w in words(5) if len(w) == 5], 3)))
