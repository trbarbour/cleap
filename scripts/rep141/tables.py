#!/usr/bin/env python3
"""Step REP141: tables with three extra lists, by a SAT solver. Without Lean, and written from the definitions.

    python3 scripts/rep141/tables.py          # the four tables of Cleap/Tests/REP141Sizes.lean, a second
    python3 scripts/rep141/tables.py --three  # which lists can go with one of three fields, some minutes
    python3 scripts/rep141/tables.py --empty  # an empty list and an absent one, for six fields, some minutes

A table for n fields has some words without repetitions. For each field m and each word u without m, as many of its words give
u when m is erased as there are extra lists that do, and one more. The extra lists that aren't empty are no words of the
table, and the empty word is one.

--three: with seven fields let one of three absent lists have the fields 0 1 2. Lean proves that each other list has another
field, and that no field but these three is in both. So without a field of one of them, the list 0 1 2 and the third are left,
with six fields. The solver says which pairs are possible there: the third list has no field of 0 1 2, or it has five fields or
more. Two such lists fit together in seven fields only if each has five, with 0 1 2 and two others. These are tried too, and none
is possible. So it seems that no absent list has three fields. Lean doesn't have this.

--empty: if one of three lists is empty and only one of the others has a field x, then without x the empty list and one absent list
are left, with six fields. The solver finds no such table. So it seems that the two others have the same fields.

It needs python-sat (pip install python-sat). Nothing in Lean relies on it.
"""
import sys
from itertools import permutations

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153


class Tables:
    def __init__(self, n):
        self.fields = range(n)
        self.words = [w for k in range(n + 1) for w in permutations(self.fields, k)]
        self.number = {w: i + 1 for i, w in enumerate(self.words)}
        self.serve = {}
        for w in self.words:
            for m in self.fields:
                self.serve.setdefault((m, self.without(m, w)), []).append(self.number[w])

    @staticmethod
    def without(m, w):
        return tuple(x for x in w if x != m)

    def find(self, extra):
        """A table with these extra lists, or None."""
        solver, top = Cadical153(), len(self.words)
        for (m, u), servers in self.serve.items():
            k = 1 + sum(self.without(m, r) == u for r in extra)
            if k > len(servers):
                return None
            clauses = CardEnc.equals(servers, k, top_id=top, encoding=EncType.seqcounter if k > 1 else EncType.pairwise)
            top = max(top, clauses.nv)
            solver.append_formula(clauses.clauses)
        solver.add_clause([self.number[()]])
        for r in extra:
            if r:
                solver.add_clause([-self.number[r]])
        found = [w for w, i in zip(self.words, solver.get_model()) if i > 0] if solver.solve() else None
        solver.delete()
        return found


def kinds(n, lists):
    """One of each kind: other names for the fields 0 to 2 and for the others, and all words read backwards."""
    seen = set()
    for r in lists:
        forms = []
        for a in ((0, 1, 2), (2, 1, 0)):  # names under which 0 1 2 stays, read forwards or backwards
            for b in permutations(range(3, n)):
                name = a + b
                forms.append(tuple(name[x] for x in (r if a[0] == 0 else r[::-1])))
        if min(forms) not in seen:
            seen.add(min(forms))
            yield r


P = (0, 1, 2)
if "--three" in sys.argv:
    six, seven = Tables(6), Tables(7)
    count = {}
    for r in kinds(6, (w for w in six.words if len(w) >= 3 and set(w) != set(P))):
        key = (len(r), len(set(r) & set(P)))
        yes, tried = count.get(key, (0, 0))
        count[key] = (yes + (six.find([P, r]) is not None), tried + 1)
    for (size, common), (yes, tried) in sorted(count.items()):
        print(f"six fields, a list of {size} with {common} of 0 1 2: {yes} of {tried} kinds are possible")
    five = [r for r in permutations(range(5)) if six.find([P, r])]
    pairs = [(q, tuple(x + 2 if x > 2 else x for x in r)) for q in five for r in five]
    print(f"seven fields, 0 1 2 and two lists of five: {sum(seven.find([P, *a]) is not None for a in pairs)} of {len(pairs)}")
elif "--empty" in sys.argv:
    six = Tables(6)
    for k in range(1, 7):
        print(f"six fields, an empty list and an absent one of {k}: {'possible' if six.find([tuple(range(k)), ()]) else 'no table'}")
else:
    full = tuple(range(5))
    for n, extra in ((3, [P, P, P[::-1]]), (5, [P, P[::-1], (0, 1, 3)]), (5, [P, (0, 1, 3), (0, 2, 3)]), (5, [full, full, ()])):
        found = Tables(n).find(extra)
        assert found is not None
        print(extra, len(found), f"words, the fields as 1 to {n}:")
        print(" ".join("".join(str(x + 1) for x in w) or "0" for w in found))
