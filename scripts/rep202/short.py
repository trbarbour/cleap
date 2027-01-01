#!/usr/bin/env python3
"""Step REP202: the patterns in which an absent list has three fields, and the twelve that step REP197's two checks differ in, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep202/short.py      # a minute

Step REP197's program excludes patterns with a list of three fields, and its kernel check says nothing of them. So the two differ in the
classes that the program excludes and that the other filters leave. For these the faces are then tried with the three fields in line,
at each place, and in a ring, as `places` in Cleap/Bridge/REP202Line.lean has it. Nothing in Lean relies on this.
"""
import sys
from collections import Counter
from itertools import combinations_with_replacement, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(HERE / "rep197"), str(HERE / "rep197a")]
import both  # noqa: E402
from counts import allowed, canon, faced, joins, read_tables, rows  # noqa: E402
from left import starry  # noqa: E402


def order(ring, a):
    """The names without `a` in the order of the pairs: `ring` is None, or the first name of the ring."""
    names = [x for x in range(7) if x != a]
    if ring is not None and a == ring + 1:
        names[ring], names[ring + 1] = ring + 2, ring
    return names


def faces(tables, ring, a):
    """The faces without `a`: the list that they lack, and for each other name what is left without it."""
    o = order(ring, a)
    return [(tuple(o[x] for x in w), {b: frozenset(v for v in (tuple(o[x] for x in v) for v in t) if b not in v) for b in o})
            for w, t in tables]


def ways(tables, c, ring):
    """Choices of names and of faces that agree for the class `c`, and how many of them have orders that fit the rules."""
    with_face = [a for a, m in enumerate(c) if faced(m)]
    others = [m for m in c if not faced(m)]
    short = next(j for j, x in enumerate(rows(c)) if x.bit_count() == 3)
    table = [faces(tables, ring, a) for a in range(7)]
    agreed = fitting = 0
    for names in permutations(range(7), len(with_face)):
        for rest in sorted(set(permutations(others))):
            p = dict(zip(names, (c[a] for a in with_face))) | dict(zip((x for x in range(7) if x not in names), rest))
            p = tuple(p[x] for x in range(7))
            r = rows(p)
            if ring is not None and r[short] != 7 << ring:
                continue
            choices = [(0, {}, [])]
            for a in names:
                lacks = [j for j in range(4) if not p[a] >> j & 1]
                want = r[lacks[0]] if lacks else 0
                fits = [f for f in table[a] if sum(1 << x for x in f[0]) == want]
                choices = [(0, known | dict.fromkeys(lacks, f[0]), [*old, (a, f)]) for _, known, old in choices for f in fits
                           if all(known.get(j, f[0]) == f[0] for j in lacks) and all(f[1][b] == g[1][a] for b, g in old)]
            agreed += len(choices)
            fitting += sum(both.fits(p, known) for _, known, _ in choices)
    return agreed, fitting


def main():
    tables = read_tables(sys.stdin)
    size = Counter(canon(p) for p in combinations_with_replacement(range(16), 7) if allowed(p))
    size = {c: n for c, n in size.items() if sum(map(faced, c)) <= 5 and c.count(15) <= 3}
    short = {c for c in size if min(x.bit_count() for x in rows(c)) < 4}
    orders = {c for c in short if both.fits(c, {})}
    alone = {c for c in short if not any(map(faced, c))}
    together = alone & orders
    for fields, lists in {(fields, lists) for fields, lists, _ in joins(tables, range(1, 6))}:
        lists = sorted(lists)
        for p in both.fillings(fields, lists):
            c = canon(p)
            if c in short:
                alone.add(c)
                if c in orders and c not in together and both.fits(p, dict(enumerate(lists))):
                    together.add(c)

    def show(name, classes):
        print(f"{name:55} {sum(size[c] for c in classes):6} patterns, {len(classes):4} classes")
    show("a list has three fields", short)
    show("the order rules leave", orders)
    show("the program leaves", together)
    show("the program leaves, without a star", {c for c in together if not starry(c)})
    show("known faces alone exclude, if in line", short - alone)
    for c in sorted(short - alone):
        print("   ", c, size[c], "the order rules", "leave it" if c in orders else "exclude it")
    show("the two checks differ", orders - together)
    for c in sorted(orders - together):
        print("   ", c, size[c], "lists:", ["".join(str(a) for a in range(7) if x >> a & 1) for x in rows(c)])
        print("    in line: choices of faces that agree, and with orders that fit:", *ways(tables, c, None))
        for k in range(5):
            print(f"    ring at {k}, {k + 1}, {k + 2}:", *ways(tables, c, k))


if __name__ == "__main__":
    main()
