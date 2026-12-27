#!/usr/bin/env python3
"""Second reading for step REP73: all tables for three and four fields whose extra word is none of their words.

It shares no code with Lean. For each word `w` a search finds all tables that give every word over the other letters once
when a letter is erased, and what is left of `w` once more, and that don't have `w`. The shape of each table is checked:
at least three letters in `w`, one direction for each pair, tight tables without a letter of `w`, and a cycle only on the
letters of `w`, in the direction of `w`, with every other letter before or after all three.
"""
from collections import Counter
from itertools import combinations, permutations


def words(s):
    return ["".join(p) for k in range(len(s) + 1) for p in permutations(s, k)]


def tables(s, w):
    need = {(m, t): 1 + (t == w.replace(m, "")) for m in s for t in words(s.replace(m, ""))}
    inc = {u: [(m, u.replace(m, "")) for m in s] for u in words(s)}
    out = []

    def go(free, need, chosen):
        best = None
        for r, n in need.items():
            if n:
                c = [u for u in inc if u in free and r in inc[u]]
                if len(c) < n:
                    return
                if best is None or len(c) - n < best[0]:
                    best = (len(c) - n, c[0])
        if best is None:
            out.append(frozenset(chosen))
            return
        u = best[1]
        less = {r: n - (r in inc[u]) for r, n in need.items()}
        go({v for v in free if v != u and all(less[r] for r in inc[v])}, less, chosen + [u])
        if best[0]:
            go(free - {u}, need, chosen)

    go({u for u in inc if u != w}, need, [])
    return out


def tight(t, s):
    return "" in t and all(sorted(w.replace(m, "") for w in t) == sorted(words(s.replace(m, ""))) for m in s)


def shape(t, s, w):
    assert len(w) >= 3
    for x, y in combinations(s, 2):
        assert (x + y in t) != (y + x in t)
    for i in w:
        rest = s.replace(i, "")
        assert tight({u for u in t if i not in u}, rest)
    cycles = [c for c in permutations(s, 3) if c[0] == min(c) and all(c[k] + c[(k + 1) % 3] in t for k in range(3))]
    if not cycles:
        return "in order"
    assert len(cycles) == 1
    a, b, c = cycles[0]
    assert w in (a + b + c, b + c + a, c + a + b)
    for o in set(s) - {a, b, c}:
        assert len({o + x in t for x in (a, b, c)}) == 1
    return "cycle"


for s in ("abc", "abcd"):
    total = Counter()
    for w in words(s):
        if w == "":
            continue  # the empty word has to be a tail
        for t in tables(s, w):
            if "" in t:
                total[len(w), shape(t, s, w)] += 1
    print(len(s), "fields:", dict(total))
    assert total[3, "cycle"] and total[3, "in order"]
