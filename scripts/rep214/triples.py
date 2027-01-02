#!/usr/bin/env python3
"""Step REP214: which patterns have three absent lists with the same three fields, and small tables for the controls. Without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep214/triples.py       # half a minute
    python3 scripts/rep214/triples.py --small                                          # needs python-sat; the order types, and how often a list can be absent
    python3 scripts/rep214/triples.py --tables                                         # needs python-sat; the tables in REP214Triples.lean

Starts from what steps REP197A and REP203 leave. Nothing in Lean relies on this.
"""
import sys
from collections import Counter
from itertools import combinations_with_replacement, permutations
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent


def words(fields):
    """All orders of different fields, as step REP150's `S₆.words` has them: by first field, the empty word first."""
    return [""] + [x + w for x in fields for w in words(fields.replace(x, ""))]


def table(fields, gone):
    """A table that lacks just these lists, if there is one: at each demand, one word and one more for each absent list that serves it."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical153
    ws = words(fields)
    var = {w: i for i, w in enumerate(ws, 1)}
    views = lambda w: [(x, w.replace(x, "")) for x in fields]  # noqa: E731
    at = {}
    more = Counter(v for g in gone for v in views(g))
    for w in ws:
        for v in views(w):
            at.setdefault(v, []).append(var[w])
    clauses, top = [[var[""]]] + [[-var[g]] for g in gone], len(ws)
    for v, lits in at.items():
        if 1 + more[v] > len(lits):
            return None
        c = CardEnc.equals(lits=lits, bound=1 + more[v], top_id=top, encoding=EncType.seqcounter)
        clauses += c.clauses
        top = max(top, c.nv)
    with Cadical153(bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        found = {w for w, v in zip(ws, s.get_model()) if v > 0}
    assert Counter(v for w in found for v in views(w)) == Counter({v: 1 + more[v] for v in at}), "counted again without the solver"
    return found


def least(ws):
    """The same lists in any order, with other names, and read backwards."""
    def named(v):
        names = list(dict.fromkeys("".join(v)))
        return tuple("".join(str(names.index(c)) for c in w) for w in v)
    return min(named(v) for u in permutations(ws) for v in (u, [w[::-1] for w in u]))


def small():
    orders = ["".join(p) for p in permutations("012")]
    for m in 1, 2, 3, 4:
        types = sorted({least(c) for c in combinations_with_replacement(orders, m)})
        print(m, "lists with the same three fields,", len(types), "order types")
        for n in 3, 4, 5:
            print(f"  with a table for {n} fields:", [" ".join(t) for t in types if table("01234"[:n], t)])
    for k in 1, 2, 3, 4:
        for n in range(k, 6):
            print(f"  {k} fields, a table for {n}: absent up to", max([m for m in range(5) if table("01234"[:n], ["01234"[:k]] * m)]), "times")


def tables():
    for n, gone in (3, ["012", "012", "210"]), (5, ["012"]), (5, ["012", "210"]), (5, ["0123", "0123"]):
        t = table("01234"[:n], gone)
        print(n, gone, len(t), " ".join(str(int("1" + w)) for w in sorted(t, key=lambda w: (len(w), w))))


def count():
    sys.path[:0] = [str(HERE.parent / d) for d in ("rep203", "rep197a")]
    import left
    from count import shapes  # step REP203's
    kept = {}
    show = left.both.show

    def keep(name, classes, size):
        kept[name] = set(classes), size
        show(name, classes, size)
    left.both.show = keep
    left.both.main()
    classes, size = kept["together"]
    classes = {c for c in classes if not left.starry(c)}

    def thrice(c):
        rows = [r for r in left.rows(c)]
        return any(n >= 3 and r.bit_count() == 3 for r, n in Counter(rows).items())

    def say(text, cs):
        print(f"{text}: {sum(size[c] for c in cs)} patterns, {len(cs)} classes")
    say("step REP197A leaves", classes)
    say("  three lists with the same three fields", [c for c in classes if thrice(c)])
    for c in sorted(c for c in classes if thrice(c)):
        print("   ", [[x for x in range(7) if r >> x & 1] for r in left.rows(c)], size[c], "step REP203:", sorted(shapes(c)))
    after = {c for c in classes if not shapes(c)}
    say("step REP203 leaves", after)
    say("left", [c for c in after if not thrice(c)])


if __name__ == "__main__":
    {"--small": small, "--tables": tables}.get(sys.argv[1] if len(sys.argv) > 1 else "", count)()
