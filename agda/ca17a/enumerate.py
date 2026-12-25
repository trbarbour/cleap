#!/usr/bin/env python3
"""Step CA17A: the order of the hybrid search, tried on every small tree. This is a test beside the proof of
agda/clients/CA17A, by two programs that share no code, and it shows which wrong machines each check would miss.

    python3 agda/ca17a/enumerate.py             the enumeration of doc/REVIEW-AGDA-AFTER-564.md, then the mutants; seconds
    python3 agda/ca17a/enumerate.py deeper      drawn trees of height up to 7, with other growths of the limit too

A tree is None (fail), an int (an answer) or (key, left, right). An answer is identified by its word: the branches taken
from the root, also those that were already decided. Only the words show an exchange of two equal values.
"""
import itertools
import random
import sys

KEYS = ("a", "b")


def trees(height):
    """Every ordered tree up to that height: 3 leaves, and choices by two keys. 21 at height 1, 885 at height 2."""
    if height == 0:
        return [None, 0, 1]
    smaller = trees(height - 1)
    return [None, 0, 1] + [(k, l, r) for k in KEYS for l in smaller for r in smaller]


def successes(tree, before):
    """The reference: every success from left to right, as (word, price, value). By recursion on the tree."""
    if tree is None:
        return []
    if isinstance(tree, int):
        return [((), 0, tree)]
    key, *sides = tree
    out = []
    for side in ((before[key],) if key in before else (False, True)):
        new = 0 if key in before else 1
        for word, price, value in successes(sides[side], {**before, key: side}):
            out.append(((side,) + word, price + new, value))
    return out


def key_of(limits):
    """The limit of the round in which a price is returned. For steps of one it is max(first limit, price)."""
    return lambda s: next((m for m in limits if s[1] <= m), None)


class Machine:
    """CA14G's `Keep`, transition by transition, with its lists in its own order. `fault` names a wrong one."""

    def __init__(self, tree, before, first, gaps=None, fault=None):
        self.now = [(first, dict(before), (), tree)]
        self.later = []            # what came last is first
        self.out = []              # in the order found
        self.gaps = gaps or itertools.repeat(0)
        self.fault = fault

    def over(self):
        return not self.now and not self.later

    def tick(self):
        if not self.now:
            gap = next(self.gaps)
            opened = []
            waiting = reversed(self.later) if self.fault == "rounds reversed" else self.later
            for path, word, key, left, right in waiting:
                pair = [(gap, {**path, key: False}, word + (False,), left), (gap, {**path, key: True}, word + (True,), right)]
                if self.fault == "sides exchanged":
                    pair.reverse()
                opened = pair + opened
            self.now, self.later = opened, []
            return
        fuel, path, word, tree = self.now.pop(0)
        if tree is None:
            return
        if isinstance(tree, int):
            self.out.append((word, tree))
            return
        key, left, right = tree
        if key in path:
            side = path[key]
            self.now.insert(0, (fuel, path, word + (side,), right if side else left))
        elif fuel == 0:
            self.later.insert(0, (path, word, key, left, right))
        else:
            self.now[:0] = [(fuel - 1, {**path, key: False}, word + (False,), left), (fuel - 1, {**path, key: True}, word + (True,), right)]


def cases():
    lookups = [{k: v for k, v in zip(KEYS, vs) if v is not None} for vs in itertools.product((None, False, True), repeat=2)]
    for tree in trees(2):
        for before in lookups:
            for first in (0, 1, 2):
                yield tree, before, first


def labelled(successes_):
    return [(w, v) for w, _, v in successes_]


def enumeration():
    runs = positions = moved = against = early = not_prefix = 0
    for tree, before, first in cases():
        dfs = successes(tree, before)
        wanted = labelled(sorted(dfs, key=lambda s: max(first, s[1])))      # Python's sort is stable
        m = Machine(tree, before, first)
        left_after_last = bool(dfs) and None
        while not m.over():
            m.tick()
            not_prefix += m.out != wanted[:len(m.out)]                       # at every pause, not only at the end
            if dfs and left_after_last is None and len(m.out) == len(dfs):
                left_after_last = not m.over()
        runs += 1
        positions += len(dfs)
        moved += wanted != labelled(dfs)
        against += m.out != wanted
        early += bool(left_after_last)
    got = dict(runs=runs, successes=positions, differ_from_depth_first=moved, against_the_rule=against,
               work_left_after_last_success=early, pauses_that_are_no_prefix=not_prefix)
    for k, v in got.items():
        print(f"{k:32} {v:6}")
    # The first five are the review's figures.
    assert list(got.values()) == [23895, 24246, 256, 0, 2412, 0], "not the figures of the review"


def mutants():
    print("\nwrong machines: runs noticed by the words, and by the values alone")
    for fault in ("rounds reversed", "sides exchanged"):
        words = values = 0
        for tree, before, first in cases():
            wanted = labelled(sorted(successes(tree, before), key=lambda s: max(first, s[1])))
            m = Machine(tree, before, first, fault=fault)
            while not m.over():
                m.tick()
            words += m.out != wanted
            values += [v for _, v in m.out] != [v for _, v in wanted]
        print(f"{fault:32} {words:6} {values:6}")
        assert words > values > 0


def deeper(count=20000, seed=17):
    rng = random.Random(seed)

    def draw(height):
        if height == 0 or rng.random() < 0.2:
            return rng.choice((None, 0, 1))
        return (rng.choice("abcdefgh"), draw(height - 1), draw(height - 1))
    moved = 0
    for _ in range(count):
        tree, before, first = draw(7), {k: rng.random() < 0.5 for k in "abcdefgh" if rng.random() < 0.15}, rng.randrange(5)
        gaps = [rng.randrange(3) for _ in range(9)] if rng.random() < 0.5 else [0] * 9
        limits = list(itertools.accumulate(gaps, lambda m, g: m + g + 1, initial=first))
        dfs = successes(tree, before)
        wanted = labelled(sorted(dfs, key=key_of(limits)))
        if not any(gaps):
            assert wanted == labelled(sorted(dfs, key=lambda s: max(first, s[1])))
        m = Machine(tree, before, first, iter(gaps))
        while not m.over():
            m.tick()
            assert m.out == wanted[:len(m.out)], (tree, before, first, gaps)
        assert m.out == wanted
        moved += wanted != labelled(dfs)
    print(f"{count} drawn trees, {moved} in another order than depth first; 0 against the rule, at every pause")


if __name__ == "__main__":
    if sys.argv[1:] == ["deeper"]:
        deeper()
    elif not sys.argv[1:]:
        enumeration()
        mutants()
    else:
        sys.exit(__doc__)
