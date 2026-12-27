#!/usr/bin/env python3
"""Counts tables and least families without the theorems of step REP88 (doc/reports/REPORT-REP88.md).

`tables(k)` finds all sets of words that are tight for `k` letters, without normalizing. `families(n)` finds all sets of
orders of the least size that meet the condition of step REP46 for `n` fields. It searches the orders of all places together,
so it doesn't use that the places are independent.
"""
from itertools import combinations, permutations


def words(letters):
    return [w for r in range(len(letters) + 1) for w in permutations(letters, r)]


def without(m, w):
    return tuple(x for x in w if x != m)


def exact(demands, options):
    """The sets of options that serve each demand exactly once."""
    by = {d: [o for o, served in options.items() if d in served] for d in demands}
    found = set()

    def go(open_, chosen):
        if not open_:
            found.add(frozenset(chosen))
            return
        d = min(open_, key=lambda d: sum(options[o] <= open_ for o in by[d]))
        for o in by[d]:
            if options[o] <= open_:
                go(open_ - options[o], chosen + [o])

    go(frozenset(demands), [])
    return found


def served(letters, w):
    """What a word does for the letters: a demand is a letter and the word that is left without it."""
    return frozenset((m, without(m, w)) for m in letters)


def tables(k):
    letters = range(k)
    options = {w: served(letters, w) for w in words(letters)}
    demands = {d for s in options.values() for d in s}
    return {t for t in exact(demands, options) if () in t}


def families(n):
    """For one letter the condition asks for the empty word and the letter, so these are the demands there."""
    options = {}
    for r in range(n + 1):
        for g in combinations(range(n), r):
            left = [x for x in range(n) if x not in g]
            for w in words(left):
                own = served(left, w) if len(left) > 1 else {w}
                options[g, w] = frozenset((g, d) for d in own)
    demands = {d for s in options.values() for d in s}
    return {f for f in exact(demands, options) if all((g, ()) in f for g, _ in options)}


if __name__ == "__main__":
    for k in range(2, 6):
        print(f"{k} letters: {len(tables(k))} tables")
    for n in range(1, 4):
        found = families(n)
        print(f"{n} fields: {len(found)} families of sizes {sorted({len(f) for f in found})}")
