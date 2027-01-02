#!/usr/bin/env python3
"""Step REP217: an independent check of class F by a SAT solver (python-sat). It shares no code with the certificates.

    python3 scripts/rep217/check.py           all 2,160 choices of three lists, their tables, and the other faces. About 10 minutes, four processes
    python3 scripts/rep217/check.py --lean    the tables of Cleap/Tests/REP217Controls.lean as numbers

The lists are p = 012, r with the fields 01234, q with 345 and one field of p, s with 01256. Only renamings are used: r has 3 before 4, and p
is 012. Exchanging 3 and 4 and reading backwards then give 2,160 choices, all of which are tried here, without step REP194's rule for r.
"""
import sys
from collections import Counter
from itertools import combinations, permutations
from multiprocessing import Pool

from pysat.solvers import Cadical153


def words(fields): return ["".join(p) for k in range(len(fields) + 1) for p in permutations(fields, k)]


def without(x, w): return w.replace(x, "")


def demands(fields, absent):
    """How many tails each demand gets: one, and one more for each absent list that serves it."""
    need = Counter({(x, without(x, w)): 1 for w in words(fields) for x in fields})
    for a in absent:
        for x in fields:
            need[x, without(x, a)] += 1
    return need


def tables(fields, absent, known=(), limit=100):
    ws = words(fields)
    number = {w: i + 1 for i, w in enumerate(ws)}
    serve: dict[tuple[str, str], list[int]] = {}
    for w in ws:
        for x in fields:
            serve.setdefault((x, without(x, w)), []).append(number[w])
    solver = Cadical153()
    solver.add_clause([number[""]])
    for a in absent:
        solver.add_clause([-number[a]])
    for w in known:
        solver.add_clause([number[w]])
    for d, n in demands(fields, absent).items():
        for c in combinations(serve[d], n + 1):
            solver.add_clause([-v for v in c])
        for c in combinations(serve[d], len(serve[d]) - n + 1):
            solver.add_clause(list(c))
    found = []
    while len(found) < limit and solver.solve():
        m = [v for v in solver.get_model() if 0 < v <= len(ws)]
        found.append(frozenset(ws[v - 1] for v in m))
        solver.add_clause([-v for v in m])
    solver.delete()
    for t in found:                 # each table once more, demand by demand
        assert not set(absent) & t and "" in t
        assert Counter((x, without(x, w)) for w in t for x in fields) == demands(fields, absent)
    return found


def back(t):
    t = tuple(w[::-1] for w in t)
    return min(rename(t, x) for x in ("34", "43"))


def rename(t, last):
    """Names so that p is 012. The two fields that only r and q have get the names `last`."""
    names = dict(zip(t[0], "012"))
    names.update(zip(last, "34"))
    names["5"] = "5"
    return tuple("".join(names[c] for c in w) for w in t)


def choices():
    all_ = {min(rename(("012", "".join(r), "".join(q)), x) for x in ("34", "43"))
            for r in permutations("01234") for x in "012" for q in permutations(x + "345")}
    return sorted({min(t, back(t)) for t in all_})


def one(t): return t, tables("012345", t)


def cut(t, x): return frozenset(w for w in t if x not in w)


def bits(t, c):
    """The number of a table in Lean, with the names of the face without field c."""
    ws: list[str] = []

    def grow(w):
        ws.append(w)
        for x in "012345":
            if x not in w:
                grow(w + x)
    grow("")
    at = {w: i for i, w in enumerate(ws)}
    return sum(1 << at["".join(str(int(x) - (x > c)) for x in w)] for w in t)


def faces(t, p, r, q):
    """What the other faces leave of a table `t` of the face without field 6."""
    out = {}
    for s in permutations("01256"):
        s = "".join(s)
        if tables("012456", [p, s], cut(t, "3"), 1):
            out[s] = [tables("0123456".replace(c, ""), [l for l in (p, r, q, s) if c not in l], cut(t, c)) for c in "34"]
    return out


def lean():
    for p, r, q in (("012", "01234", "5243"), ("012", "21034", "4305"), ("012", "34120", "0354"), ("012", "34120", "0435")):
        t, = tables("012345", (p, r, q))
        print(p, r, q, hex(bits(t, "6")))
        if r == "01234":
            for c in "34":
                u, = tables("0123456".replace(c, ""), [p, "56210"], cut(t, c))
                print("   without", c, hex(bits(u, c)))


def main():
    if sys.argv[1:] == ["--lean"]:
        return lean()
    cs = choices()
    print(len(cs), "choices of r and q")
    with Pool(4) as pool:
        left = [(t, ts) for t, ts in pool.imap_unordered(one, cs, 8) if ts]
    for (p, r, q), ts in sorted(left):
        print(f"{p} {r} {q}: {len(ts)} table, {len(ts[0])} tails")
        for t in ts:
            f = faces(t, p, r, q)
            pairs = [(s, a, b) for s, (x, y) in f.items() for a in x for b in y if cut(a, "4") == cut(b, "3")]
            print("   with a table without 3:", sorted(f), "  and one without 4 that agrees:", sorted(s for s, _, _ in pairs))
            for c in "012":
                if c not in q:
                    print(f"   tables without {c}:", len(tables("0123456".replace(c, ""), [q], cut(t, c))))


if __name__ == "__main__":
    main()
