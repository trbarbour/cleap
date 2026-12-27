#!/usr/bin/env python3
"""Step REP119: where the fields of two extra lists p and q can be, in the order of the fields. Without Lean.

The seven fields are 0 to 6, in the order of their pairs. Each part of the fields that has neither all of p nor all of q has a
tight table. The greatest such parts lack one common field, or one field of p only and one of q only. Each part gets one of
the normal tables, as it stands, and two parts must have the same tails over the fields that both have. The tables come from
scripts/rep74/check.py, which searches for them.

    places.py          the counts for the seven sizes (about 5 minutes, nearly all for the size 4, 4, 1)
    places.py --small  the filter keeps every table with four fields (seconds)
"""
import sys
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).parent.parent / "rep74"))
sys.dont_write_bytecode = True
import check  # noqa: E402

SIZES = [(6, 4, 3), (5, 5, 3), (5, 4, 3), (5, 4, 2), (4, 4, 3), (4, 4, 2), (4, 4, 1)]
ALL = tuple(range(7))


@lru_cache(None)
def normal(n):
    return [frozenset(tuple(ord(c) - ord("a") for c in w) for w in t) for t in check.normal_tables(n)]


def within(table, part):
    """The tails over the part."""
    return frozenset(w for w in table if set(w) <= set(part))


@lru_cache(None)
def tables(part):
    """The normal tables with the fields of the part, in their order, as names."""
    return [frozenset(tuple(part[i] for i in w) for w in t) for t in normal(len(part))]


@lru_cache(None)
def agree(f, g):
    """Which tables of the parts f and g have the same tails over the fields that both have."""
    both = tuple(x for x in f if x in g)
    left, right = ([within(t, both) for t in tables(h)] for h in (f, g))
    return np.array([[a == b for b in right] for a in left])


def without(*fields):
    return tuple(x for x in ALL if x not in fields)


def choices(parts):
    """All choices of one table for each part that agree in pairs."""
    out = [()]
    for k, f in enumerate(parts):
        out = [c + (j,) for c in out for j in range(len(tables(f))) if all(agree(parts[i], f)[c[i], j] for i in range(k))]
    return out


def count(common, only_p, only_q):
    """The choices for the parts with six fields, those of them that go on, and the choices for all parts."""
    faces = [without(c) for c in common]
    rows = [[without(x, y) for y in only_q] for x in only_p]
    row = [np.array(choices(r)) for r in rows]
    fit = {}
    for i, j in combinations(range(len(rows)), 2):
        fit[i, j] = np.ones((len(row[i]), len(row[j])), dtype=bool)
        for a, f in enumerate(rows[i]):
            for b, g in enumerate(rows[j]):
                fit[i, j] &= agree(f, g)[row[i][:, a][:, None], row[j][:, b][None, :]]
    six = choices(faces)
    live = total = 0
    for c in six:
        some = []
        for r, parts in zip(row, rows):
            ok = np.ones(len(r), dtype=bool)
            for f, a in zip(faces, c):
                for b, g in enumerate(parts):
                    ok &= agree(f, g)[a, r[:, b]]
            some.append(np.nonzero(ok)[0])
        if len(rows) == 1:
            n = len(some[0])
        elif len(rows) == 2:
            n = int(fit[0, 1][np.ix_(some[0], some[1])].sum())
        else:
            a, b, d = (fit[i, j][np.ix_(some[i], some[j])].astype(np.int64) for i, j in ((0, 1), (1, 2), (0, 2)))
            n = int(((a @ b) * d).sum())
        total += n
        live += n > 0
    return len(six), live, total


def placements(a, b, c):
    """If p and q have one length, only one of the two orders counts."""
    for common in combinations(ALL, c):
        for only_p in combinations(without(*common), a - c):
            for only_q in combinations(without(*common, *only_p), b - c):
                if a != b or only_p < only_q:
                    yield common, only_p, only_q


def counts():
    pairs = {(i, j): int(agree(without(i), without(j)).sum()) for i, j in combinations(ALL, 2)}
    print("choices for two faces:", pairs)
    print("none for:", [p for p, n in pairs.items() if not n])
    print("p q common | placements | six-field choices exist | all choices exist | six-field choices | go on | all choices")
    for a, b, c in SIZES:
        got = [count(*p) for p in placements(a, b, c)]
        six, live, total = zip(*got)
        print(a, b, c, "|", len(got), "|", sum(n > 0 for n in six), "|", sum(n > 0 for n in total), "|", sum(six), "|",
              sum(live), "|", sum(total), flush=True)


def small():
    """Every table for four fields with a surplus from two absent lists of three or four fields, by a search that knows
    nothing of parts. Each one in normal order passes the filter."""
    names = tuple(range(4))
    words = [w for k in range(5) for w in permutations(names, k)]
    serves = {w: [(m, tuple(x for x in w if x != m)) for m in names] for w in words}
    demands = sorted({d for w in words for d in serves[w]})
    servers = {d: [w for w in words if d in serves[w]] for d in demands}

    def search(p, q):
        need = dict.fromkeys(demands, 1)
        for d in serves[p] + serves[q]:
            need[d] += 1
        for d in serves[()]:
            need[d] -= 1
        used = {(), p, q}

        def go(chosen):
            open_ = []
            for d, n in need.items():
                if n > 0:
                    free = [w for w in servers[d] if w not in used and all(need[e] > 0 for e in serves[w])]
                    open_.append((len(free) - n, d, free))
            if not open_:
                yield frozenset(chosen)
                return
            slack, _, free = min(open_)
            if slack < 0:
                return
            w = free[0]
            used.add(w)
            for d in serves[w]:
                need[d] -= 1
            yield from go(chosen + [w])
            for d in serves[w]:
                need[d] += 1
            yield from go(chosen)
            used.remove(w)

        return go([()])

    lists = [w for w in words if len(w) >= 3]
    found = ordered = 0
    for p in lists:
        for q in lists:
            if (len(q), q) > (len(p), p):
                continue
            parts = [s for k in (2, 3) for s in combinations(names, k) if not set(p) <= set(s) and not set(q) <= set(s)]
            for t in search(p, q):
                found += 1
                if all((x, y) in t for x, y in combinations(names, 2)):
                    ordered += 1
                    assert all(within(t, s) in tables(s) for s in parts), (p, q)
    print("tables with four fields:", found, "of them in normal order:", ordered, "all pass")


small() if sys.argv[1:] == ["--small"] else counts()
