#!/usr/bin/env python3
"""Step REP220: what the order rules of steps REP205 to REP207 and the proved exclusions exclude together, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep220/join.py          # some minutes, four processes

All numbers are for the same starting set: the 4,393 patterns in 325 classes that step REP197A leaves. The filters are:
  5, 6, 7  the rules of steps REP205, REP206 and REP207, each with the eleven older ones, with one order for each list and known faces
  2        step REP202's class, which REP197A's program excludes already although its theorem was later
  3        step REP203's five shapes of three lists
  8        step REP208's group of five classes
  next     steps REP214, REP215 and REP217, whose theorems came at the same time as this step: not part of the joined test
Each rule is used alone and with the others, and a class that two rules leave separately and not together is shown. Nothing in Lean relies on this.
"""
import io
import contextlib
import re
import sys
from itertools import combinations, permutations
from multiprocessing import Pool
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(HERE / "rep203"), str(HERE / "rep197a"), str(HERE / "rep197")]
import both  # noqa: E402
import left  # noqa: E402
from count import shapes  # noqa: E402
from counts import canon, faced, joins, read_tables, rows  # noqa: E402



def survivors(name):
    """The second lists that a step has proved to be the only ones, read from its Lean file, so that there is no copy here."""
    text = (HERE.parent / "Cleap" / "Tests" / name).read_text()
    body = text.split("def survivors : List Word := ", 1)[1].split("\n\n", 1)[0]
    return {tuple(map(int, w.split(","))) for w in re.findall(r"\[([\d, ]+)\]", body)}


# how many fields two lists have and share, and the second list in the names of the first
RULES = {"5": ((4, 5, 3), survivors("REP205Five.lean")), "6": ((4, 5, 4), survivors("REP206Five.lean")),
         "7": ((5, 5, 5), survivors("REP207Orders.lean"))}
assert [len(ws) for _, ws in RULES.values()] == [8, 8, 14]
GROUP = {canon(p) for p in ((3, 3, 7, 13, 13, 14, 15), (3, 3, 13, 13, 13, 14, 15), (3, 5, 7, 11, 14, 14, 15),
                            (3, 5, 11, 11, 14, 14, 15), (3, 5, 11, 14, 14, 14, 15))}
OLD = dict(both.RULES)


def has(c, sh):
    """Whether just three lists lack some field and have this shape: how many fields each has, each two share, all share."""
    for m in c:
        out = [i for i in range(4) if not m >> i & 1]
        for o in permutations(out if len(out) == 3 else [], 3):
            p, q, r = ({n for n, x in enumerate(c) if x >> i & 1} for i in o)
            if (len(p), len(q), len(r), len(p & q), len(p & r), len(q & r), len(p & q & r)) == sh:
                return True
    return False


def others(c):
    """Steps REP214 (classes A to C and more), REP215 (D and more) and REP217 (F)."""
    w = words(c)
    return any(len(x) == 3 and w.count(x) > 2 for x in w) or has(c, (4, 3, 3, 3, 3, 3, 3)) or c == canon((1, 3, 6, 6, 13, 13, 15))


def start(text):
    kept = {}
    both.show = lambda name, cs, size: kept.__setitem__(name, (set(cs), size))
    sys.stdin = io.StringIO(text)
    with contextlib.redirect_stdout(io.StringIO()):
        both.main()
    cs, size = kept["together"]
    return {c for c in cs if not left.starry(c)}, size


def allowed(job):
    """The classes that these rules leave, with known faces that agree."""
    names, text, base = job
    both.RULES.clear()
    both.RULES.update(OLD)
    for n in names:
        key, words = RULES[n]
        both.RULES[key] = words
    fit = {c for c in base if both.fits(c, {})}
    done = {c for c in fit if not any(map(faced, c))}
    for fields, lists in {(fields, lists) for fields, lists, _ in joins(read_tables(io.StringIO(text)), range(1, 6))}:
        lists = sorted(lists)
        for p in both.fillings(fields, lists):
            c = canon(p)
            if c in fit and c not in done and both.fits(p, dict(enumerate(lists))):
                done.add(c)
    return names, done


def words(c): return [''.join(str(f) for f in range(7) if r >> f & 1) for r in rows(c)]


def main():
    text = sys.stdin.read()
    base, size = start(text)

    def count(cs): return f"{sum(size[c] for c in cs):5} patterns {len(cs):4} classes"
    subsets = ["".join(s) for k in range(4) for s in combinations("567", k)]
    with Pool(4) as pool:
        rule = dict(pool.map(allowed, [(s, text, base) for s in subsets], 1))
    assert rule[""] == base
    print("start", count(base))
    shape, group = {c for c in base if not shapes(c)}, base - GROUP
    print("  alone:")
    alone = {"REP205's rule": rule["5"], "REP206's rule": rule["6"], "REP207's rule": rule["7"], "REP203's shapes": shape, "REP208's group": group}
    for name, cs in alone.items():
        print(f"{name:34} leaves {count(cs)}, excludes {count(base - cs)}")
    print("  rules together:")
    for s in subsets[1:]:
        cs = rule[s]
        apart = set.intersection(*(rule[x] for x in s))
        print(f"{' + '.join('REP20' + x for x in s):34} leaves {count(cs)}; separately and then together {count(apart)}")
        for c in sorted(apart - cs)[:5]:
            print("     left by each alone, not by all:", words(c), size[c], c)
    print("  one after the other:")
    now = base
    for name, cs in (("REP203", shape), ("REP205", rule["5"]), ("and REP206", rule["56"]), ("and REP207", rule["567"]), ("REP208", group)):
        new = now & cs
        print(f"{name:34} {count(new)}, {count(now - new)} less")
        now = new
    new = {c for c in now if not others(c)}
    print(f"{'next: REP214, REP215, REP217':34} {count(new)}, {count(now - new)} less")
    print("  refused by orders alone, without known faces:")
    both.RULES.clear()
    both.RULES.update(OLD)
    both.RULES.update(dict(RULES.values()))
    print("   ", [(words(c), size[c]) for c in base if not both.fits(c, {})])
    print("  without one:")
    parts = {"REP203": shape, "REP208": group}
    for x in ("REP203", "REP208", "5", "6", "7", ""):
        cs = rule["567".replace(x, "") if x in "567" and x else "567"]
        for k, v in parts.items():
            if k != x:
                cs = cs & v
        print(f"{x or 'none':34} {count(cs)}")
    print("  overlap of the exclusions:")
    for (a, x), (b, y) in combinations(alone.items(), 2):
        print(f"{a} and {b}: {count((base - x) & (base - y))}")
    for k in range(5):
        cs = [c for c in now if c.count(15) == k]
        if cs:
            print(f"  left with {k} fields in all lists: {count(cs)}")


if __name__ == "__main__":
    main()
