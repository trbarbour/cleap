#!/usr/bin/env python3
"""Step REP205: what the rule for lists with four fields and five, three of them common, excludes for seven fields, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep205/effect.py      # a minute

Patterns, classes, known faces and the eleven older rules are those of scripts/rep197/both.py and scripts/rep197a/left.py. "pairs" asks only that
each pair of lists has orders that obey its rule, "one order" that each list has one order for all its pairs. Nothing in Lean relies on this.
"""
import sys
from itertools import combinations_with_replacement, permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep197a"))
import left  # noqa: E402  (it also adds the paths of the other two)
import both  # noqa: E402
from counts import allowed, canon, faced, joins, read_tables, rows  # noqa: E402

KEY = 4, 5, 3
NEW = {tuple(map(int, w)) for w in "02345 04512 04521 12453 21045 21453 45013 45321".split()}


def paired(p):
    """Has each pair of lists orders that obey its rule?"""
    r = rows(p)

    def lists(i):
        return permutations([f for f in range(7) if r[i] >> f & 1])
    return all(any(both.label(a, b) in ok for a in lists(i) for b in lists(j)) for (i, j), ok in both.edges(p).items())


def main():
    size = {}
    for p in combinations_with_replacement(range(16), 7):
        if allowed(p):
            size[canon(p)] = size.get(canon(p), 0) + 1
    size = {c: n for c, n in size.items() if sum(map(faced, c)) <= 5 and c.count(15) <= 3}
    old = dict(both.RULES)

    def show(name, classes):
        print(f"{name:48} {sum(size[c] for c in classes):6} patterns {len(classes):5} classes")

    def concerned(c):
        r = rows(c)
        for m in set(c):
            miss = [r[j] for j in range(4) if not m >> j & 1]
            if len(miss) == 2 and (*sorted(x.bit_count() for x in miss), (miss[0] & miss[1]).bit_count()) == KEY:
                return True
        return False

    show("all", size)
    show("with a field that such a pair lacks", [c for c in size if concerned(c)])
    fit = {}
    for name, rules in ("new rule alone", {KEY: NEW}), ("eleven rules", old), ("eleven and the new one", {**old, KEY: NEW}):
        both.RULES.clear()
        both.RULES.update(rules)
        show(f"{name}, pairs", [c for c in size if paired(c)])
        fit[name] = {c for c in size if both.fits(c, {})}
        show(f"{name}, one order", fit[name])
    # with known faces, which have orders too, and without the stars of step REP196
    seen = {"eleven rules": set(), "eleven and the new one": set()}
    faces = {(fields, lists) for fields, lists, _ in joins(read_tables(sys.stdin), range(1, 6))}
    for name, done in seen.items():
        if KEY not in both.RULES or name == "eleven rules":
            both.RULES.clear()
            both.RULES.update(old)
        if name != "eleven rules":
            both.RULES[KEY] = NEW
        done |= {c for c in fit[name] if not any(map(faced, c))}
        for fields, lists in faces:
            lists = sorted(lists)
            for p in both.fillings(fields, lists):
                c = canon(p)
                if c in fit[name] and c not in done and both.fits(p, dict(enumerate(lists))):
                    done.add(c)
        seen[name] = {c for c in done if not left.starry(c)}
        show(f"{name}, known faces, stars", seen[name])
    a, b = seen.values()
    for name, key in ("fields in all four lists", lambda c: c.count(15)), ("fields with a known face", lambda c: sum(map(faced, c))):
        for k in sorted({key(c) for c in a}):
            x, y = ([c for c in s if key(c) == k] for s in (a, b))
            print(f"  {k} {name}: {sum(size[c] for c in x)} ({len(x)}) before, {sum(size[c] for c in y)} ({len(y)}) after")
    gone = sorted(a - b, key=lambda c: (-size[c], c))
    print("examples that go:", [(rows(c), size[c]) for c in gone[:3]])


if __name__ == "__main__":
    main()
