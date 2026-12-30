#!/usr/bin/env python3
"""Step REP175: how many patterns pass each test, counted without Lean.

    python3 scripts/rep175/counts.py      # half a minute

A pattern says for each of seven fields which lists have it, as a number with one bit for each list. A class takes patterns
together that differ in the order of the lists. Nothing in Lean relies on this.
"""
from itertools import combinations_with_replacement, permutations


def lengths(p, k):
    return [sum(m >> i & 1 for m in p) for i in range(k)]


def missing(m, k):
    return [i for i in range(k) if not m >> i & 1]


def canon(p, k):
    return min(tuple(sorted(sum((m >> s[i] & 1) << i for i in range(k)) for m in p)) for s in permutations(range(k)))


def count(k, tests):
    left = list(combinations_with_replacement(range(1 << k), 7))
    for name, test in [("all", lambda p: True)] + tests:
        left = [p for p in left if test(p)]
        print(f"  {name:32} {len(left):7} patterns {len({canon(p, k) for p in left}):5} classes "
              f"{len({tuple(sorted(lengths(p, k))) for p in left}):4} lengths")


def long(k, n):
    return lambda p: min(lengths(p, k)) >= n


def zero(k, n):
    return lambda p: p.count((1 << k) - 1) <= n


def one(k, n):
    return lambda p: all(lengths(p, k)[g[0]] >= n for m in set(p) for g in [missing(m, k)] if len(g) == 1)


def apart(p):
    for m in set(p):
        g = missing(m, 4)
        if len(g) == 2 and lengths(p, 4)[g[0]] == 3 and all((x >> g[0] & 1) == (x >> g[1] & 1) for x in p):
            return False
    return True


print("four absent lists")
count(4, [("three fields or more", long(4, 3)), ("no list left: four faces", zero(4, 4)),
          ("one left: four fields or more", one(4, 4)), ("two left: not the same three", apart)])
print("the empty list and three absent")
count(3, [("two fields or more", long(3, 2)), ("only the empty one: three faces", zero(3, 3)),
          ("one with it: five fields or more", one(3, 5))])
