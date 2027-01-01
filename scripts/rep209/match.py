#!/usr/bin/env python3
"""Step REP209: which arrangements of three tight faces each pattern with three common fields allows, without Lean.

    lake env lean scripts/rep186/tables.lean > tables.txt
    python3 scripts/rep209/match.py < tables.txt               # five seconds: the arrangements of each class, and how many need more than 1,961 tails
    python3 scripts/rep209/match.py lean < tables.txt          # the same, then the rows of `classes` in Cleap/Tests/REP209Weak.lean
    python3 scripts/rep209/match.py bounds < tables.txt        # recomputes all bounds with scripts/rep198/bounds.py (ten minutes, needs highspy)

The classes are step REP196's 117: three fields in all four lists, orders that fit the eleven rules, known faces that agree, no star. An arrangement
is a field with the number of its table for each of the three, where the seven fields are named along the pairs of the table. It counts for a class if
there are tables for all other faces with at most one absent list that agree with it and with each other, and orders for the lists that fit the rules.
BOUNDS are thousandths of tails, in whole numbers from the weights. The weights are large and aren't kept. Nothing in Lean relies on this: the kernel
checks the choice of tables for each class itself.
"""
import sys
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path

sys.dont_write_bytecode = True
SCRIPTS = Path(__file__).resolve().parent.parent
for s in "rep197a", "rep197", "rep186", "rep120", "rep198":
    sys.path.insert(0, str(SCRIPTS / s))
import both  # noqa: E402
import left  # noqa: E402
from counts import allowed, canon, faced, joins, raised, read_tables, rows  # noqa: E402

WEAK = [((4, 1), (5, 1), (6, 1)), ((2, 0), (3, 0), (4, 0)), ((1, 2), (3, 0), (4, 0)), ((2, 4), (3, 4), (4, 4))]
KIND = (2, 5), (3, 0), (4, 3)  # step REP198's strong one
BOUNDS = {
    ((0, 1), (1, 1), (2, 1)): 1957138, ((0, 2), (1, 2), (2, 2)): 1956999, ((0, 2), (1, 2), (2, 3)): 1957565,
    ((0, 2), (1, 3), (2, 2)): 1958934, ((0, 2), (1, 3), (2, 3)): 1957849, ((0, 3), (1, 2), (2, 2)): 1957630,
    ((0, 3), (1, 2), (2, 3)): 1959235, ((0, 3), (1, 3), (2, 2)): 1957802, ((0, 3), (1, 3), (2, 3)): 1956999,
    ((0, 4), (1, 0), (2, 0)): 1957194, ((0, 4), (1, 4), (2, 4)): 1956999, ((0, 4), (1, 4), (2, 5)): 1957666,
    ((0, 4), (1, 5), (2, 4)): 1958060, ((0, 4), (1, 5), (2, 5)): 1957499, ((0, 5), (1, 0), (2, 0)): 1957999,
    ((0, 5), (1, 4), (2, 4)): 1957467, ((0, 5), (1, 4), (2, 5)): 1957926, ((0, 5), (1, 5), (2, 4)): 1957499,
    ((0, 5), (1, 5), (2, 5)): 1957137, ((1, 2), (2, 3), (3, 0)): 1958873, ((1, 2), (2, 3), (4, 0)): 1958873,
    ((1, 2), (3, 0), (4, 0)): 1958624, ((2, 0), (3, 0), (4, 0)): 1957999, ((2, 0), (3, 0), (4, 3)): 1960177,
    ((2, 0), (3, 0), (4, 4)): 1958811, ((2, 0), (3, 0), (4, 5)): 1959837, ((2, 0), (3, 0), (5, 1)): 1958624,
    ((2, 0), (3, 3), (4, 0)): 1962384, ((2, 0), (3, 3), (4, 3)): 1961607, ((2, 0), (3, 3), (4, 4)): 1962759,
    ((2, 0), (3, 3), (4, 5)): 1964424, ((2, 0), (3, 4), (4, 0)): 1961013, ((2, 0), (3, 4), (4, 3)): 1962689,
    ((2, 0), (3, 4), (4, 4)): 1960160, ((2, 0), (3, 4), (4, 5)): 1961500, ((2, 0), (3, 5), (4, 0)): 1962384,
    ((2, 0), (3, 5), (4, 3)): 1965477, ((2, 0), (3, 5), (4, 4)): 1962396, ((2, 0), (3, 5), (4, 5)): 1960995,
    ((2, 0), (4, 5), (5, 1)): 1958873, ((2, 1), (3, 1), (4, 1)): 1958650, ((2, 2), (3, 2), (4, 2)): 1958650,
    ((2, 3), (3, 0), (4, 0)): 1959837, ((2, 3), (3, 0), (4, 3)): 1962228, ((2, 3), (3, 0), (4, 4)): 1962761,
    ((2, 3), (3, 0), (4, 5)): 1964224, ((2, 3), (3, 3), (4, 0)): 1960995, ((2, 3), (3, 3), (4, 3)): 1959111,
    ((2, 3), (3, 3), (4, 4)): 1959703, ((2, 3), (3, 3), (4, 5)): 1960213, ((2, 3), (3, 4), (4, 0)): 1961500,
    ((2, 3), (3, 4), (4, 3)): 1960152, ((2, 3), (3, 4), (4, 4)): 1959388, ((2, 3), (3, 4), (4, 5)): 1960102,
    ((2, 3), (3, 5), (4, 0)): 1964424, ((2, 3), (3, 5), (4, 3)): 1961261, ((2, 3), (3, 5), (4, 4)): 1960709,
    ((2, 3), (3, 5), (4, 5)): 1960213, ((2, 4), (3, 0), (4, 0)): 1958811, ((2, 4), (3, 0), (4, 3)): 1963515,
    ((2, 4), (3, 0), (4, 4)): 1961506, ((2, 4), (3, 0), (4, 5)): 1962761, ((2, 4), (3, 3), (4, 0)): 1962396,
    ((2, 4), (3, 3), (4, 3)): 1959891, ((2, 4), (3, 3), (4, 4)): 1960222, ((2, 4), (3, 3), (4, 5)): 1960709,
    ((2, 4), (3, 4), (4, 0)): 1960160, ((2, 4), (3, 4), (4, 3)): 1959766, ((2, 4), (3, 4), (4, 4)): 1959020,
    ((2, 4), (3, 4), (4, 5)): 1959388, ((2, 4), (3, 5), (4, 0)): 1962759, ((2, 4), (3, 5), (4, 3)): 1961119,
    ((2, 4), (3, 5), (4, 4)): 1960222, ((2, 4), (3, 5), (4, 5)): 1959703, ((2, 5), (3, 0), (4, 0)): 1960177,
    ((2, 5), (3, 0), (4, 3)): 1965903, ((2, 5), (3, 0), (4, 4)): 1963515, ((2, 5), (3, 0), (4, 5)): 1962228,
    ((2, 5), (3, 3), (4, 0)): 1965477, ((2, 5), (3, 3), (4, 3)): 1961210, ((2, 5), (3, 3), (4, 4)): 1961119,
    ((2, 5), (3, 3), (4, 5)): 1961261, ((2, 5), (3, 4), (4, 0)): 1962689, ((2, 5), (3, 4), (4, 3)): 1961458,
    ((2, 5), (3, 4), (4, 4)): 1959766, ((2, 5), (3, 4), (4, 5)): 1960152, ((2, 5), (3, 5), (4, 0)): 1961607,
    ((2, 5), (3, 5), (4, 3)): 1961210, ((2, 5), (3, 5), (4, 4)): 1959891, ((2, 5), (3, 5), (4, 5)): 1959111,
    ((3, 0), (4, 5), (5, 1)): 1958873, ((4, 0), (5, 0), (6, 3)): 1957999, ((4, 0), (5, 0), (6, 4)): 1957194,
    ((4, 1), (5, 1), (6, 1)): 1956999, ((4, 1), (5, 1), (6, 5)): 1957630, ((4, 1), (5, 5), (6, 1)): 1958934,
    ((4, 1), (5, 5), (6, 5)): 1957802, ((4, 2), (5, 2), (6, 2)): 1957138, ((4, 3), (5, 3), (6, 3)): 1957137,
    ((4, 3), (5, 3), (6, 4)): 1957499, ((4, 3), (5, 4), (6, 3)): 1957926, ((4, 3), (5, 4), (6, 4)): 1957666,
    ((4, 4), (5, 3), (6, 3)): 1957499, ((4, 4), (5, 3), (6, 4)): 1958060, ((4, 4), (5, 4), (6, 3)): 1957467,
    ((4, 4), (5, 4), (6, 4)): 1956999, ((4, 5), (5, 1), (6, 1)): 1957565, ((4, 5), (5, 1), (6, 5)): 1959235,
    ((4, 5), (5, 5), (6, 1)): 1957849, ((4, 5), (5, 5), (6, 5)): 1956999,
}


def backwards(words):
    return frozenset("".join(str(6 - int(x)) for x in reversed(w)) for w in words)


def check(faces):
    """All bounds again. An arrangement and the same read backwards have one bound."""
    import bounds
    words = {k: frozenset("".join(map(str, w)) for a, i in k for w in faces[a][i][1]) for k in BOUNDS}
    known = {}
    for k, ws in words.items():
        if ws not in known:
            unit = 1 << 30
            total = sum(bounds.weigh(ws, "".join(str(a) for a, _ in k), unit).values())
            known[ws] = known[backwards(ws)] = 799 * 1000 + total * 1000 // unit
            print(k, known[ws], flush=True)
        assert abs(known[ws] - BOUNDS[k]) <= 1, (k, known[ws], BOUNDS[k])


def main():
    tables = read_tables(sys.stdin)
    faces = [raised(tables, a) for a in range(7)]
    size = Counter(canon(p) for p in combinations_with_replacement(range(16), 7) if allowed(p))
    fit = {c for c in size if sum(map(faced, c)) <= 5 and c.count(15) == 3 and both.fits(c, {}) and not left.starry(c)}
    seen, witness, done = defaultdict(set), {}, set()
    for fields, lists, choice in joins(tables, range(3, 6)):
        key = tuple((a, choice[a]) for a in fields if not faces[a][choice[a]][0])
        if len(key) != 3 or (fields, lists, key) in done:
            continue
        done.add((fields, lists, key))
        ordered = sorted(lists)
        for p in both.fillings(fields, ordered):
            c = canon(p)
            if c in fit and key not in seen[c] and both.fits(p, dict(enumerate(ordered))):
                seen[c].add(key)
                witness[c, key] = p, [choice.get(a, 0) for a in range(7)]
    seen = {c: s for c, s in seen.items() if s}
    used = set().union(*seen.values())
    assert used == set(BOUNDS)
    print(f"{len(seen)} classes, {sum(size[c] for c in seen)} patterns, {len(used)} arrangements, "
          f"{sum(b > 1961000 for b in BOUNDS.values())} of them with a bound above 1,961")
    print("classes, arrangements that each allows, of these with a bound above 1,961")
    for (n, m), k in sorted(Counter((len(s), sum(BOUNDS[x] > 1961000 for x in s)) for s in seen.values()).items()):
        print(f"{k:4} {n:4} {m:4}")
    print(f"with the strong arrangement {KIND}: {sum(KIND in s for s in seen.values())} classes")
    print(f"without any of 1,961 tails or fewer: {sum(all(BOUNDS[x] > 1961000 for x in s) for s in seen.values())} classes")
    print(f"without one of the four weak ones: {sum(not set(WEAK) & s for s in seen.values())} classes")
    for c, s in sorted(seen.items()):
        if len(s) == 1:
            print("just one:", " | ".join("".join(str(f) for f in range(7) if r >> f & 1) for r in rows(c)), *s)
    if sys.argv[1:] == ["lean"]:
        for row in sorted([*zip(*witness[c, next(k for k in WEAK if k in s)])] for c, s in seen.items()):
            print(f"  {row},")
    if sys.argv[1:] == ["bounds"]:
        check(faces)


if __name__ == "__main__":
    main()
