#!/usr/bin/env python3
"""Step CA28J: a model of its own of CA11J's search by rounds, for first limits 0 and 1.

A word has one letter for each transition: the answer, or `_` for none.
Usage: check.py [largest number of choices]
"""
import sys
from collections import Counter

LEAVES = ("fail", "7", "8")


def trees(choices):
    if choices == 0:
        yield from LEAVES
        return
    for left in range(choices):
        for a in trees(left):
            for b in trees(choices - 1 - left):
                for key in (0, 1):
                    yield (key, a, b)


def word(first, tree):
    out, stack, waiting = [], [(first, (), tree)], []
    while stack or waiting:
        out.append("_")
        if not stack:
            # The first that waited is searched first, so it goes on top.
            for path, key, a, b in reversed(waiting):
                stack += [(0, path + ((key, 1),), b), (0, path + ((key, 0),), a)]
            waiting = []
            continue
        fuel, path, t = stack.pop()
        if t == "fail":
            continue
        if isinstance(t, str):
            out[-1] = t
            continue
        key, a, b = t
        side = dict(path).get(key)
        if side is not None:
            stack.append((fuel, path, b if side else a))
        elif fuel == 0:
            waiting.append((path, key, a, b))
        else:
            stack += [(fuel - 1, path + ((key, 1),), b), (fuel - 1, path + ((key, 0),), a)]
    return "".join(out)


def page(w, budget):
    return w[:budget].replace("_", ""), budget >= len(w)


def budgets(w, u):
    return [b for b in range(max(len(w), len(u)) + 1) if page(w, b) != page(u, b)]


def main():
    most = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    leaves, zero, one = set(LEAVES), {}, {}
    for n in range(most + 1):
        for t in trees(n):
            zero[t], one[t] = word(0, t), word(1, t)
            if t not in leaves:
                assert zero[t] == "_" + one[t], t
                assert zero[t][:2] == "__" and len(zero[t]) >= 4, t
                assert zero[t][2] == (t[1] if t[1] in ("7", "8") else "_"), t
    leaf = {zero[t] for t in leaves}
    branch = {zero[t] for t in zero if t not in leaves}
    print(f"{len(zero)} trees, {len(leaf | branch)} words with first limit 0")
    alone = Counter()
    for w in branch:
        for u in branch:
            if w < u:
                b = budgets(w, u)
                assert b[0] >= 3
                if len(b) == 1:
                    alone[b[0]] += 1
        for u in leaf:
            b = budgets(w, u)
            assert b[:2] == [1, 2]
    print(f"budgets that alone show a difference: {dict(sorted(alone.items()))}; a leaf and a choice always differ at 1 and 2")
    mixed = Counter(b[0] for w in branch for u in {one[t] for t in one if t not in leaves} for b in [budgets(w, u)] if len(b) == 1)
    print(f"with first limits 0 and 1: {dict(sorted(mixed.items()))}")


main()
