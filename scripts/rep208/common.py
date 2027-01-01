#!/usr/bin/env python3
"""Step REP208: the patterns with few fields in all four absent lists, and which of them have a table, without Lean.

    lake env lean scripts/rep186/tables.lean > /tmp/tables.txt                      # a few seconds
    python3 scripts/rep208/common.py < /tmp/tables.txt                                # the counts, half a minute
    python3 scripts/rep208/common.py --search 0 1 < /tmp/tables.txt                   # with at most one common field, an hour
    python3 scripts/rep208/common.py --search 2 3 4 < /tmp/tables.txt                 # the others, several hours

The search needs `pip install python-sat`. It gives the fields their names along a line, which is right if all lists have four fields or more.
For each choice of names and of faces that agree, with orders that fit the rules, it takes the fields with faces and adds others, one
more at each step. All words with these fields that lack a field with a face are known. Whether a table has the other words is a question
for the solver. "left" says how many choices are left after each step, and a class is excluded if the last number is 0. At the last step
all seven fields are there, so a choice that is left would be a table. Nothing in Lean relies on this.
"""
import contextlib
import io
import sys
import time
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(HERE / "rep197"), str(HERE / "rep197a")]
import both  # noqa: E402
from counts import faced, read_tables, rows  # noqa: E402
from left import starry  # noqa: E402  (step REP197A's)

TWELVE = (3, 3, 5, 6, 13, 14, 15)  # step REP202's class, which `both` excludes already


def lengths(c):
    return sorted(x.bit_count() for x in rows(c))


def classes(lines):
    """Step REP197A's classes that are left, and how many patterns each has."""
    kept = {}
    both.show = lambda name, cs, size: kept.__setitem__(name, (set(cs), size))
    sys.stdin = io.StringIO("".join(lines))
    with contextlib.redirect_stdout(io.StringIO()):
        both.main()
    left, size = kept["together"]
    left = {c for c in left if not starry(c)}
    assert TWELVE not in left
    return left, size


class Faces:
    """For each name `a` the tables without it: the list that they lack, and their words."""

    def __init__(self, lines):
        tables, names = read_tables(lines), range(7)
        self.faces = [[(tuple(x + (x >= a) for x in w), frozenset(tuple(x + (x >= a) for x in v) for v in t)) for w, t in tables] for a in names]
        self.cut = [[{b: frozenset(v for v in t if b not in v) for b in names if b != a} for _, t in self.faces[a]] for a in names]

    def choices(self, c):
        """All ways to name the fields of `c`, with faces that agree and with orders that fit: the masks, the known lists, the faces."""
        for p in sorted(set(permutations(c))):
            r = rows(p)
            ways = [({}, {})]
            for a in sorted((a for a in range(7) if faced(p[a])), key=lambda a: -p[a].bit_count()):
                lacks = [j for j in range(4) if not p[a] >> j & 1]
                want = r[lacks[0]] if lacks else 0
                ways = [(known | dict.fromkeys(lacks, w), chosen | {a: i}) for known, chosen in ways for i, (w, _) in enumerate(self.faces[a])
                        if sum(1 << x for x in w) == want and all(known.get(j, w) == w for j in lacks)
                        and all(self.cut[a][i][b] == self.cut[b][j][a] for b, j in chosen.items())]
            for known, chosen in ways:
                if both.fits(p, known):
                    yield p, known, chosen

    def known(self, chosen):
        """Is a word in the table? None if all fields with faces are in it."""
        def says(w):
            return next((w in self.faces[a][i][1] for a, i in chosen.items() if a not in w), None)
        return says


@cache
def words(names):
    return [w for n in range(len(names) + 1) for w in permutations(names, n)]


def possible(names, lists, known):
    """A table for the fields `names` that lacks these lists, each a set of fields and its order or None. `known` tells of some words."""
    from pysat.solvers import Cadical153
    var = {w: i + 1 for i, w in enumerate(words(names))}
    top, absent = len(var), []
    with Cadical153() as s:
        s.add_clause([var[()]])
        for fields, order in lists:
            orders = {}
            for w in [order] if order else permutations([x for x in names if fields >> x & 1]):
                top += 1
                orders[w] = top
                s.add_clause([-top, -var[w]])
            s.add_clause(list(orders.values()))
            for a, b in combinations(orders.values(), 2):
                s.add_clause([-a, -b])
            absent.append(orders)
        for w, v in var.items():
            if (k := known(w)) is not None:
                s.add_clause([v if k else -v])
        for x in names:
            for u in words(tuple(y for y in names if y != x)):  # one word of these, and one more for each list that is one of them
                serve = [u] + [(*u[:i], x, *u[i:]) for i in range(len(u) + 1)]
                more = []
                for orders in absent:
                    if here := [orders[w] for w in serve if w in orders]:
                        top += 1
                        for a in here:
                            s.add_clause([-a, top])
                        s.add_clause([-top, *here])
                        more.append(top)
                lits, want = [var[w] for w in serve] + [-a for a in more], 1 + len(more)
                for c in combinations(lits, len(lits) - want + 1):
                    s.add_clause(list(c))
                for c in combinations(lits, want + 1):
                    s.add_clause([-a for a in c])
        if not s.solve():
            return None
        true = set(s.get_model())
        return [w for w in var if var[w] in true], [next(w for w in orders if orders[w] in true) for orders in absent]


def passes(faces, p, known, chosen, n):
    """Is there a table for the fields with faces and any `n` others?"""
    r, says = rows(p), faces.known(chosen)
    for more in combinations([x for x in range(7) if x not in chosen], n):
        names = tuple(sorted([*chosen, *more]))
        fields = sum(1 << x for x in names)
        if not possible(names, [(r[j], known.get(j)) for j in range(4) if not r[j] & ~fields], says):
            return False
    return True


def search(job):
    faces, c = job
    start, left = time.time(), []
    some = list(faces.choices(c))
    for n in range(8 - sum(map(faced, c))):
        some = [x for x in some if passes(faces, *x, n)]
        left.append(len(some))
        if not some:
            break
    return c, left, round(time.time() - start)


def main():
    lines = sys.stdin.readlines()
    left, size = classes(lines)
    print("left:", sum(size[c] for c in left), "patterns,", len(left), "classes")
    for t in range(5):
        some = [c for c in left if c.count(15) == t]
        short = [c for c in some if min(lengths(c)) < 4]
        print(f"{t} common fields: {sum(size[c] for c in some)} patterns, {len(some)} classes, "
              f"{sum(size[c] for c in short)} ({len(short)}) of them with a list of three fields")
    groups = defaultdict(list)
    for c in left:
        if c.count(15) < 2:
            groups[c.count(15), sum(map(faced, c)), tuple(lengths(c))].append(c)
    print("common fields, fields with faces, lengths: patterns, classes")
    for k, some in sorted(groups.items(), key=lambda x: -sum(size[c] for c in x[1])):
        print(*k, sum(size[c] for c in some), sorted(some))
    for c in left:  # all that the lists have together
        assert sum(lengths(c)) + sum(max(0, 2 - m.bit_count()) for m in c) == 14 + sum(map(faced, c)) + c.count(15)
    if "--search" in sys.argv:
        wanted = set(map(int, sys.argv[sys.argv.index("--search") + 1:]))
        some = sorted((c for c in left if c.count(15) in wanted and min(lengths(c)) >= 4), key=lambda c: (c.count(15), lengths(c), c))
        faces, excluded = Faces(lines), 0
        with Pool() as pool:
            for c, steps, seconds in pool.imap(search, [(faces, c) for c in some]):
                excluded += not steps[-1]
                print(c, size[c], "left", steps, f"{seconds} s", flush=True)
        print(excluded, "of", len(some), "classes excluded")


if __name__ == "__main__":
    main()
