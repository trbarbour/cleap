#!/usr/bin/env python3
"""REP110: an independent count of the tables that lack two tails with the same three fields.

Written from the definitions. It shares no code with the Lean search or with certificate.rs. Letters are fields, words are
tails. For each letter c and each word u without c, a table has one word that gives u when c is erased, and one more for each
absent word that gives u as well. The empty word is there.

1. For three to five letters: all tables without abc and q, for each order q of a, b and c.
2. For six letters there is none without abc and cba. The words ab and ca, and de, df and ef, may be taken to be there, since
   each table has them under other names or read backwards. Step 1 shows the four ways for a, b and c.

    python3 scripts/rep110/check.py            # some seconds
"""
from itertools import permutations


def words(letters):
    return ["".join(p) for j in range(len(letters) + 1) for p in permutations(letters, j)]


def search(letters, absent, given, found):
    """All tables with the words `given`. Returns the number of steps."""
    cover = {w: [(c, w.replace(c, "")) for c in letters] for w in words(letters)}
    need = {d: 1 for ds in cover.values() for d in ds}
    for w in absent:
        for d in cover[w]:
            need[d] += 1
    free = {d: set() for d in need}
    for w, ds in cover.items():
        for d in ds:
            free[d].add(w)
    steps = 0

    def drop(w, undo):
        for d in cover[w]:
            free[d].discard(w)
        undo.append(w)

    def take(w, undo):
        """Takes w. The words of a demand with nothing left to give go."""
        drop(w, undo)
        for d in cover[w]:
            need[d] -= 1
        for d in cover[w]:
            if need[d] == 0:
                for v in list(free[d]):
                    drop(v, undo)

    def back(w, undo):
        for d in cover[w]:
            need[d] += 1
        for v in reversed(undo):
            for d in cover[v]:
                free[d].add(v)

    def go(chosen):
        nonlocal steps
        steps += 1
        open_ = [d for d in need if need[d] > 0]
        if not open_:
            found(frozenset(chosen))
            return
        d = min(open_, key=lambda d: len(free[d]) - need[d])
        if len(free[d]) < need[d]:
            return
        # with the first free word, or without it
        w = min(free[d])
        undo = []
        take(w, undo)
        go(chosen + [w])
        back(w, undo)
        undo = []
        drop(w, undo)
        go(chosen)
        for v in undo:
            for e in cover[v]:
                free[e].add(v)

    for w in absent:
        for d in cover[w]:
            free[d].discard(w)
    for w in given:
        assert all(w in free[d] for d in cover[w]), w
        take(w, [])
    go(list(given))
    return steps


def main():
    for n in (3, 4, 5):
        counts = {}
        for q in permutations("abc"):
            tables = set()
            search("abcde"[:n], ["abc", "".join(q)], [""], tables.add)
            counts["".join(q)] = len(tables)
            if n == 3 and tables:
                pairs = sorted(" ".join(sorted(w for w in t if len(w) == 2)) for t in tables)
        print(n, "fields: tables without abc and q, by q:", counts)
        assert all((k > 0) == (q == "cba") for q, k in counts.items())
        if n == 3:
            print("  the pairs in them:", ", ".join(pairs))
            assert pairs == ["ab ac cb", "ab ca cb", "ac ba bc", "ba bc ca"]
    tables = set()
    steps = search("abcdef", ["abc", "cba"], ["", "ab", "ca", "de", "df", "ef"], tables.add)
    print(f"6 fields: {len(tables)} tables without abc and cba, {steps} steps")
    assert not tables


main()
