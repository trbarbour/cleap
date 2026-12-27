"""Step REP111: count again, without Lean, how arrangements of six letters fit together, and look for the reason why an
extra list of two letters is impossible.

    python3 scripts/rep111/gluing.py    # a second

An arrangement says which of three letters is in the middle, for each triple. The words are tuples of letters. Nothing in
Lean relies on this script.
"""

from itertools import combinations, permutations

REAL = "bbaadefedabccdffedcf"  # the letter in the middle of abc, abd, abe, ...
TRIPLES = list(combinations(range(6), 3))


def kinds():
    """The arrangement under all names. Backwards it is the same."""
    middles = {t: "abcdef".index(m) for t, m in zip(TRIPLES, REAL)}
    return {frozenset((frozenset(r[i] for i in t), r[m]) for t, m in middles.items()) for r in permutations(range(6))}


def side(all_kinds, x):
    """All arrangements on the letters 0 to 6 without x."""
    names = [i for i in range(7) if i != x]
    return [{frozenset(names[i] for i in t): names[m] for t, m in k} for k in all_kinds]


def agree(a, b):
    return all(b.get(t, m) == m for t, m in a.items())


def without(m, w):
    return tuple(x for x in w if x != m)


def settle(inside, outside, extra):
    """Words of the letters 0 to 3 that must be there or can't be, if `extra` is the extra list. No case distinction."""
    demands = {}
    for w in (w for k in range(1, 5) for w in permutations(range(4), k)):
        for m in range(4):
            demands.setdefault((m, without(m, w)), []).append(w)
    inside, outside = set(inside), set(outside)
    while True:
        before = len(inside), len(outside)
        for (m, u), words in demands.items():
            need = 1 + (without(m, extra) == u)
            there = [w for w in words if w in inside]
            free = [w for w in words if w not in inside and w not in outside]
            if len(there) > need or len(there) + len(free) < need:
                return False
            if len(there) == need:
                outside |= set(free)
            elif len(there) + len(free) == need:
                inside |= set(free)
        if before == (len(inside), len(outside)):
            return True


sides = [side(kinds(), x) for x in range(4)]
two = [(a, b) for a in sides[0] for b in sides[1] if agree(a, b)]
three = [(*s, c) for s in two for c in sides[2] if all(agree(a, c) for a in s)]
four = [(*s, d) for s in three for d in sides[3] if all(agree(a, d) for a in s)]
print(f"arrangements: {len(sides[0])}; two, three, four that agree: {len(two)}, {len(three)}, {len(four)}")
assert (len(sides[0]), len(two), len(three), len(four)) == (90, 90, 12, 0)

both = [
    any(a[frozenset((1, y, z))] == y == b[frozenset((0, y, z))] for y, z in permutations(range(2, 7), 2)) for a, b in two
]
print(f"pairs with one letter in the middle of 1, y, z and of 0, y, z: {sum(both)} of {len(both)}")
assert all(both)

start = [(1, 2, 3), (3, 2, 1), (0, 2, 3), (3, 2, 0)]
assert settle([], [(0, 1)], (0, 1)), "without these words nothing is wrong"
assert not settle(start, [(0, 1)], (0, 1))
print("that is impossible if the extra list is 0 1 and absent")
