#!/usr/bin/env python3
"""Step REP197: the patterns of four absent lists that known faces and the order rules leave, alone and together, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep197/both.py      # half a minute

Patterns, classes and the joins of faces are those of scripts/rep186/counts.py. The rules are those of doc/NOTE-LEAN-1570-FACES.md.
"together": a choice of faces that agree in pairs gives some lists with their order. The other lists have an order such that all rules
hold, with the same names for the fields. "one by one" only asks for both separately. Nothing in Lean relies on this.
"""
import sys
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep186"))
from counts import allowed, canon, faced, joins, read_tables, rows, show  # noqa: E402

RULES = {key: {tuple(map(int, w)) for w in words.split()} for key, words in {
    (3, 3, 0): "345", (3, 3, 1): "", (3, 3, 2): "", (3, 4, 1): "", (3, 4, 2): "", (3, 4, 3): "",
    (3, 5, 2): "01345 10345 34512 34521", (3, 5, 3): "01234 12034 20134 21034 34012 34120 34201 34210",
    (4, 4, 2): "4052 1435", (4, 4, 3): "", (4, 4, 4): "1032"}.items()}


def label(p, q):
    names = [*p, *(x for x in q if x not in p)]
    return tuple(names.index(x) for x in q)


def edges(p):
    """The pairs of lists that some field lacks alone, the shorter one first, and what the second one can be."""
    r = rows(p)
    size = [x.bit_count() for x in r]
    out = {}
    for m in set(p):
        miss = sorted((j for j in range(4) if not m >> j & 1), key=size.__getitem__)
        if len(miss) == 2:
            i, j = miss
            key = size[i], size[j], (r[i] & r[j]).bit_count()
            if key in RULES:
                out[i, j] = RULES[key]
    return out


def fits(p, known):
    """Are there orders of the lists that obey the rules? `known` has the order of some."""
    e, r = edges(p), rows(p)

    def go(left, w):
        if not left:
            return True
        i, *rest = left
        for u in [known[i]] if i in known else permutations([f for f in range(7) if r[i] >> f & 1]):
            now = {**w, i: u}
            if all(label(now[a], now[b]) in ok for (a, b), ok in e.items() if a in now and b in now) and go(rest, now):
                return True
        return False
    return all(e.values()) and go(sorted({i for pair in e for i in pair}, key=lambda i: r[i].bit_count()), {})


def fillings(fields, lists):
    """The patterns with these faces, in the names of the faces: two lists or more lack each other field."""
    free = [1 << j for j in range(len(lists), 4)]
    mask = [sum((a in w) << j for j, w in enumerate(lists)) for a in range(7)]
    options = [[mask[a] + sum(free)] if a in fields else
               [m for bits in product((0, 1), repeat=len(free)) if not faced(m := mask[a] + sum(b * x for b, x in zip(bits, free)))]
               for a in range(7)]
    return product(*options)


def main():
    size = Counter(canon(p) for p in combinations_with_replacement(range(16), 7) if allowed(p))
    size = {c: n for c, n in size.items() if sum(map(faced, c)) <= 5 and c.count(15) <= 3}
    show("REP186A", size, size)
    orders = {c for c in size if fits(c, {})}
    show("orders", orders, size)
    joined = {c for c in size if not any(map(faced, c))}
    together = joined & orders
    for fields, lists in {(fields, lists) for fields, lists, _ in joins(read_tables(sys.stdin), range(1, 6))}:
        lists = sorted(lists)
        for p in fillings(fields, lists):
            c = canon(p)
            if c in size:
                joined.add(c)
                if c in orders and c not in together and fits(p, dict(enumerate(lists))):
                    together.add(c)
    show("faces", joined, size)
    show("one by one", joined & orders, size)
    show("together", together, size)
    for name, classes in ("REP186A", size), ("orders", orders), ("faces", joined), ("one by one", joined & orders), ("together", together):
        print(f"{name:18} classes by the number of fields with a face:", dict(sorted(Counter(sum(map(faced, c)) for c in classes).items())))


if __name__ == "__main__":
    main()
