#!/usr/bin/env python3
"""Step REP186: how many patterns of four absent lists are left, counted without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep186/counts.py      # a few seconds

A pattern says for each of seven fields which of the four lists have it, as a number with one bit for each list. A class takes
patterns together that differ in the order of the lists. Fields that one list lacks at most have a face among step REP152's
tables. "proved" is what REP186Four.lean excludes: six such fields or more. "joined" also takes away the patterns whose faces are
in no choice of tables that agree in pairs. "REP183": at most three fields are in all
lists, which REP186AJoin.lean proves too. Nothing in Lean relies on this.
"""
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product


def words(k):
    out = []

    def grow(w):
        out.append(w)
        for x in range(k):
            if x not in w:
                grow((*w, x))
    grow(())
    return out


# --- step REP175A's patterns, 18,294 of them, as step REP175A filters them ---

def rows(p):
    return [sum((m >> j & 1) << i for i, m in enumerate(p)) for j in range(4)]


def allowed(p):
    r = rows(p)
    size = [x.bit_count() for x in r]
    if min(size) < 3 or p.count(15) > 4 or sum(n < 7 for n in size) < 2:
        return False
    for m in set(p):
        miss = [j for j in range(4) if not m >> j & 1]
        if len(miss) == 1 and size[miss[0]] < 4 or len(miss) == 2 and size[miss[0]] == 3 and r[miss[0]] == r[miss[1]]:
            return False
    return True


ORDERS = [[sum((m >> s[j] & 1) << j for j in range(4)) for m in range(16)] for s in permutations(range(4))]


@lru_cache(None)
def canon_sorted(p):
    return min(tuple(sorted(t[m] for m in p)) for t in ORDERS)


def canon(p):
    return canon_sorted(tuple(sorted(p)))


def faced(m):
    return m.bit_count() >= 3


# --- choices of faces that agree in pairs ---

def read_tables(lines):
    six = words(6)
    tables = []
    for line in lines:
        w, n = line.split("|")
        tables.append((tuple(map(int, w.split())), frozenset(v for i, v in enumerate(six) if int(n) >> i & 1)))

    def back(w):
        return tuple(5 - x for x in reversed(w))
    seen = {t for _, t in tables}
    for w, t in list(tables):
        t = frozenset(map(back, t))
        if t not in seen:
            seen.add(t)
            tables.append((back(w), t))
    return tables


def raised(tables, a):
    return [(tuple(x + (x >= a) for x in w), frozenset(tuple(x + (x >= a) for x in v) for v in t)) for w, t in tables]


def joins(tables, sizes):
    """For each set of fields of these sizes the choices of faces that agree: the fields, the lists that they lack, the numbers of the faces."""
    faces = [raised(tables, a) for a in range(7)]
    cut = [[[frozenset(v for v in t if c not in v) for _, t in faces[a]] for c in range(7)] for a in range(7)]
    fits = {}
    for a, c in permutations(range(7), 2):
        same = defaultdict(int)
        for j, t in enumerate(cut[c][a]):
            same[t] |= 1 << j
        fits[a, c] = [same[t] for t in cut[a][c]]

    def grow(left, can):
        if not left:
            yield {}
            return
        a = min(left, key=lambda a: can[a].bit_count())
        rest = [c for c in left if c != a]
        for i in range(len(tables)):
            if can[a] >> i & 1:
                now = {c: can[c] & fits[a, c][i] for c in rest}
                if all(now.values()):
                    for choice in grow(rest, now):
                        yield {**choice, a: i}

    for k in sizes:
        for fields in combinations(range(7), k):
            for choice in grow(list(fields), dict.fromkeys(fields, (1 << len(tables)) - 1)):
                lack = {a: faces[a][i][0] for a, i in choice.items()}
                lists = frozenset(w for w in lack.values() if w)
                if len(lists) <= 4 and all(w == lack[a] or a in w for a in fields for w in lists):
                    yield fields, lists, choice


def serves(fields, lists):
    """The classes of the patterns with these faces: what isn't known of the other fields is free, but two lists lack each."""
    lists = sorted(lists)
    free = [1 << j for j in range(len(lists), 4)]
    mask = [sum((a in w) << j for j, w in enumerate(lists)) for a in range(7)]
    options = [combinations_with_replacement(
        [m for bits in product((0, 1), repeat=len(free)) if not faced(m := v + sum(b * x for b, x in zip(bits, free)))], n)
        for v, n in Counter(mask[a] for a in range(7) if a not in fields).items()]
    face = [mask[a] + sum(free) for a in fields]
    for choice in product(*map(list, options)):
        yield canon([*face, *(m for ms in choice for m in ms)])


def show(name, classes, size):
    by = Counter()
    for c in classes:
        by[sum(map(faced, c))] += size[c]
    print(f"{name:18} {sum(by.values()):6} patterns {len(classes):5} classes, by the number of fields with a face:", dict(sorted(by.items())))


def main():
    size = Counter(canon(p) for p in combinations_with_replacement(range(16), 7) if allowed(p))
    show("REP175A", size, size)
    show("proved", [c for c in size if sum(map(faced, c)) <= 5], size)
    show("proved, REP183", [c for c in size if sum(map(faced, c)) <= 5 and c.count(15) <= 3], size)
    left = {c for c in size if not any(map(faced, c))}
    found = {(fields, lists) for fields, lists, _ in joins(read_tables(sys.stdin), range(1, 8))}
    print("choices of lists by the number of fields with a face:", dict(sorted(Counter(len(f) for f, _ in found).items())))
    for fields, lists in found:
        left.update(c for c in serves(fields, lists) if c in size)
    show("joined", left, size)
    show("joined, proved", [c for c in left if sum(map(faced, c)) <= 5], size)
    show("all three", [c for c in left if sum(map(faced, c)) <= 5 and c.count(15) <= 3], size)


if __name__ == "__main__":
    main()
