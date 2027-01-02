#!/usr/bin/env python3
"""Step REP206: what the rule for a list of four fields and one of five that has them all excludes for seven fields, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep206/effect.py          # a minute
    ... | python3 scripts/rep206/effect.py joined      with step REP205's rule among the older ones

First the patterns that are left, as in scripts/rep205/effect.py. The rule excludes none, so then the orders are counted: for each pattern that
fits the older rules, how many choices of one order for each list with a rule obey all rules, and how many choices of an order for each list at each
field by itself. Reading everything backwards takes one choice to another, so "half" shows what goes wrong if a rule has only one of each two orders
that turn into each other. Nothing in Lean relies on this.
"""
import sys
from functools import cache
from itertools import permutations
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep205"))
import effect  # noqa: E402
import both  # noqa: E402
from counts import allowed, canon, faced, rows  # noqa: E402

KEY = 4, 5, 4
NEW = {tuple(map(int, w)) for w in "01432 10423 02341 24013 04321 21043 12304 43012".split()}
FREE = {(*q[:i], 4, *q[i:]) for q in permutations(range(4)) for i in range(5)}  # no rule
HALF = {tuple(map(int, w)) for w in "01432 02341 04321 12304".split()}


@cache
def partners(a, b, ok):
    """For each order of the fields `a` the orders of `b` that obey the rule."""
    bs = list(permutations(b))
    return {p: frozenset(q for q in bs if both.label(p, q) in ok) for p in permutations(a)}


def numbers(c):
    """How many choices obey all rules with one order for each list, and how many if each pair of lists is taken by itself."""
    r = [tuple(f for f in range(7) if x >> f & 1) for x in rows(c)]
    links = {pair: partners(r[pair[0]], r[pair[1]], frozenset(ok)) for pair, ok in both.edges(c).items()}
    lists = sorted({i for pair in links for i in pair}, key=lambda i: len(r[i]))

    def go(left, w):
        if not left:
            return 1
        i, *rest = left
        can = None
        for (a, b), link in links.items():
            if b == i and a in w:
                can = link[w[a]] if can is None else can & link[w[a]]
        total = 0
        for p in permutations(r[i]) if can is None else can:
            if all(w[b] in link[p] for (a, b), link in links.items() if a == i and b in w):
                total += go(rest, {**w, i: p})
        return total
    return go(lists, {}), prod(sum(map(len, link.values())) for link in links.values())


def main():
    if sys.argv[1:] == ["joined"]:
        both.RULES[effect.KEY] = effect.NEW
    effect.KEY, effect.NEW = KEY, NEW
    old = dict(both.RULES)
    effect.main()
    size = {}
    for p in effect.combinations_with_replacement(range(16), 7):
        if allowed(p):
            size[canon(p)] = size.get(canon(p), 0) + 1
    both.RULES.clear()
    both.RULES.update(old)
    some = [c for c in size if sum(map(faced, c)) <= 5 and c.count(15) <= 3 and both.fits(c, {})]

    def touched(c):
        both.RULES[KEY] = NEW
        found = len(both.edges(c))
        del both.RULES[KEY]
        return found > len(both.edges(c))
    some = [c for c in some if touched(c)]
    print(f"{len(some)} classes that fit the older rules have such a pair. The number of choices, one order for each list, and each pair by itself:")
    seen = {}
    for name, rule in ("without it", FREE), ("the rule", NEW), ("half", HALF):
        both.RULES[KEY] = rule
        now = {c: numbers(c) for c in some}
        seen.setdefault(name, now)
        for k, what in enumerate(("one order for each list", "each pair by itself")):
            print(f"  {name}, {what}: {sum(n[k] for n in now.values())} choices, {sum(n[k] == 0 for n in now.values())} classes without any")
    for name in ("the rule", "half"):
        shares = [[seen["without it"][c][k] / seen[name][c][k] for c in some] for k in (0, 1)]
        print(f"  {name} leaves one of so many choices: {min(shares[0]):.0f} to {max(shares[0]):.0f} with one order, "
              f"{min(shares[1]):.0f} to {max(shares[1]):.0f} by itself")


if __name__ == "__main__":
    main()
