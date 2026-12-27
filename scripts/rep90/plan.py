#!/usr/bin/env python3
"""Step REP90: the plan of the search for a shorter list, fixed and committed before it ran.

Question: is there a list of fewer than 1,999 tails for seven fields (step REP79), from a fresh start with a symmetry that
step REP63 didn't have? It had 21 single renamings. Here the symmetry is a group from two renamings, which may also turn the
tails round.

Budget: at most 3 hours of processor time, on 4 processors.
  1. `groups`: one group for each kind that two elements generate, of order 2 to 48. A kind is what `kind` computes, so two
     different groups can count as one. 10 seconds for each, seed 1. At most 360 groups.
  2. The 12 groups with the shortest lists: 60 seconds each for the seeds 2 to 5.
  3. The 4 shortest lists of stage 2, at most two for a group: 15 minutes each without a symmetry, seed 1, from that list.
Stop: at the end of stage 3, whatever came out. A list of fewer than 1,999 tails goes on to the exchanges of step REP79.
Nothing else is run for longer after the results are known.

    python3 scripts/rep90/plan.py groups > /tmp/kinds
"""
import random
import sys
from itertools import permutations

FIELDS = 7
IDENTITY = (tuple(range(FIELDS)), False)


def times(a, b):
    return tuple(a[0][x] for x in b[0]), a[1] != b[1]


def closure(generators, most):
    group, todo = {IDENTITY}, [IDENTITY]
    while todo:
        x = todo.pop()
        for g in generators:
            y = times(g, x)
            if y not in group:
                if len(group) == most:
                    return None
                group.add(y)
                todo.append(y)
    return group


def cycles(p):
    seen, sizes = set(), []
    for x in range(FIELDS):
        n = 0
        while x not in seen:
            seen.add(x)
            x, n = p[x], n + 1
        if n:
            sizes.append(n)
    return tuple(sorted(sizes))


def orbits(group):
    """The sizes of the orbits of the fields, and of the ordered pairs."""
    fields = sorted(len({g[0][x] for g in group}) for x in range(FIELDS))
    pairs = sorted(len({((g[0][y], g[0][x]) if g[1] else (g[0][x], g[0][y])) for g in group})
                   for x, y in permutations(range(FIELDS), 2))
    return tuple(fields), tuple(pairs)


def kind(group):
    return tuple(sorted((cycles(p), back) for p, back in group)), orbits(group)


def groups():
    elements = [(p, back) for p in permutations(range(FIELDS)) for back in (False, True)]
    first = {}
    for e in elements:
        first.setdefault((cycles(e[0]), e[1]), e)
    choose, kinds = random.Random(90), {}
    for a in first.values():
        for b in [IDENTITY] + choose.sample(elements, 1200):
            group = closure([a, b], 48)
            if group and len(group) > 1:
                kinds.setdefault(kind(group), (len(group), a, b))
    return sorted(kinds.values())


def text(e):
    return "".join(map(str, e[0])) + ("r" if e[1] else "")


if __name__ == "__main__" and sys.argv[1:] == ["groups"]:
    for order, a, b in groups()[:360]:
        print(order, text(a) + "," + text(b))
