#!/usr/bin/env python3
"""Second reading for step REP71: all tables with one tail too many, for three fields, and those of each kind for four.

It shares no code with Lean. For three fields every set of six words with the empty one is tried. For four fields the
tables with a given extra word `w` that isn't in them (or is empty) are found by a search, and `w` is read back from
what is left over. Expected: 3 tables with the empty word as the extra one for three fields, 42 for four, as in
doc/NOTE-ONE-EXTRA-TAIL.md (#928).
"""
from collections import Counter
from itertools import combinations, permutations


def words(s):
    return ["".join(p) for k in range(len(s) + 1) for p in permutations(s, k)]


def surplus(table, s):
    """The word that is there once more, for each letter left out, or None if a word is missing."""
    r = {}
    for m in s:
        c = Counter(w.replace(m, "") for w in table)
        targets = words(s.replace(m, ""))
        if any(c[t] == 0 for t in targets):
            return None
        more = [t for t in c for _ in range(c[t] - (t in targets))]
        assert len(more) == 1
        r[m] = more[0]
    return r


def fits(r, s):
    return [w for w in words(s) if all(w.replace(m, "") == r[m] for m in s)]


def tables(s, w):
    """The tables whose projections are complete, with those of `w` once more, and without `w` unless it is empty."""
    rows = {(m, t): 1 + (t == w.replace(m, "")) for m in s for t in words(s.replace(m, ""))}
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
            out.append(chosen)
            return
        u = best[1]
        less = {r: n - (r in inc[u]) for r, n in need.items()}
        go({v for v in free if v != u and all(less[r] for r in inc[v])}, less, chosen + [u])
        if best[0]:
            go(free - {u}, need, chosen)

    go({u for u in inc if u != w or not w}, rows, [])
    return [t for t in out if "" in t]


kinds = Counter()
for rest in combinations(words("abc")[1:], 5):
    table = ("",) + rest
    r = surplus(table, "abc")
    if r is None:
        continue
    for i, j in combinations("abc", 2):
        assert r[i].replace(j, "") == r[j].replace(i, "")
    f = fits(r, "abc")
    assert len(f) <= 1
    kinds["no word" if not f else "empty" if f == [""] else "present" if f[0] in table else "absent"] += 1
print("three fields:", dict(kinds))
assert kinds["no word"] == 12 and kinds["empty"] == 3

for w, n in (("", 42), ("a", 0), ("ab", 0), ("abc", 18), ("abcd", 23)):
    found = tables("abcd", w)
    for t in found:
        assert len(t) == 17 and fits(surplus(t, "abcd"), "abcd") == [w]
    print("four fields, extra word", repr(w), "not in the table unless empty:", len(found))
    assert len(found) == n
