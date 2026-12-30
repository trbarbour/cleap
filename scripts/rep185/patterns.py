#!/usr/bin/env python3
"""Step REP185: patterns of three absent lists beside the empty one, for seven fields. Counted without Lean's definitions.

    python3 scripts/rep185/patterns.py

A pattern says for each field which of the three lists have it. It is counted here as three sets of fields, up to the names of the
fields (patterns), and up to these and the order of the lists (classes). doc/reports/REPORT-REP185.md has the table."""
from itertools import combinations_with_replacement, permutations

FIELDS = range(7)


def sets(pattern):
    """The three lists as sets of fields. The bits of `pattern[x]` say which lists have the field `x`."""
    return [frozenset(x for x in FIELDS if pattern[x] >> i & 1) for i in range(3)]


def before(pattern):
    """What step REP175 asks: two fields or more in each list, three fields at most in all lists, and a list that is alone in a face has
    five fields or more."""
    lists = sets(pattern)
    faces = [[a for a in lists if x not in a] for x in FIELDS]
    return min(map(len, lists)) >= 2 and sum(not f for f in faces) <= 3 and all(len(f[0]) >= 5 for f in faces if len(f) == 1)


def three(pattern):
    """No list with three fields is alone among them."""
    lists = sets(pattern)
    return all(sum(b <= a for b in lists) >= 2 for a in lists if len(a) == 3)


def two(pattern):
    """No two lists have the same two fields."""
    lists = sets(pattern)
    return all(lists.count(a) == 1 for a in lists if len(a) == 2)


def common(pattern):
    """No list with two fields is in both others, if these have three fields or more and one of them has four."""
    lists = sets(pattern)
    for i, a in enumerate(lists):
        others = lists[:i] + lists[i + 1:]
        if len(a) == 2 and all(a <= b and len(b) >= 3 for b in others) and max(map(len, others)) >= 4:
            return False
    return True


def kind(pattern):
    """The same for all orders of the lists."""
    return min(tuple(sorted(sum((m >> i & 1) << p[i] for i in range(3)) for m in pattern)) for p in permutations(range(3)))


def row(patterns):
    everywhere = lambda p: sum(m == 7 for m in p)
    kinds = {kind(p) for p in patterns}
    lengths = {tuple(sorted(map(len, sets(p)))) for p in patterns}
    return ([sum(everywhere(p) == z for p in patterns) for z in range(4)], [sum(everywhere(p) == z for p in kinds) for z in range(4)],
            len(patterns), len(kinds), len(lengths))


def main():
    left = [p for p in combinations_with_replacement(range(8), 7) if before(p)]
    rows = [("step REP175", row(left))]
    for name, test in [("three", three), ("same_two", two), ("common_two", common)]:
        left = [p for p in left if test(p)]
        rows.append((name, row(left)))
    for name, (patterns, kinds, p, k, l) in rows:
        print(f"{name:12} {p:4} patterns {patterns}  {k:3} classes {kinds}  {l:3} lengths")
    assert [r[1][2:] for r in rows] == [(189, 58, 29), (139, 44, 25), (114, 35, 22), (87, 30, 18)]
    turned = {tuple(sorted(sum((m >> i & 1) << q[i] for i in range(3)) for m in p)) for p in left for q in permutations(range(3))}
    assert turned == set(left)
    print("the patterns that are left, up to the order of the lists:")
    for p in sorted({kind(p) for p in left}, key=lambda p: (sum(m == 7 for m in p), sorted(map(len, sets(p))), p)):
        print("  ", sum(m == 7 for m in p), sorted(map(len, sets(p))), [sorted(a) for a in sets(p)])


main()
