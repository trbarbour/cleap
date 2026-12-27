#!/usr/bin/env python3
"""Step REP87: do nine tests decide where the first field settles the second one? It shares no code with Lean.

A field is a decision tree over shared coins. A piece ends, tosses, or asks for a field. All tosses show the same place,
also those of the environment, so a toss of the piece can pass for one of a field (the case that the proofs leave open).
Every pair of pieces up to a size is compared: if the nine tests agree, `y` and `2y` have to agree.
"""

import itertools
import sys
from collections import defaultdict

X1, X2, RUN = 0, 1, 2
FIELDS = [(X1,), (X2,), (X1, X2)]
SIX = {"21y": (X2, X1, RUN), "1y": (X1, RUN), "1y2": (X1, RUN, X2), "2y1": (X2, RUN, X1), "y12": (RUN, X1, X2),
       "yy": (RUN, RUN)}
GOAL = [(RUN,), (X2, RUN)]


def coin(name, zero=False, one=True):
    """A field that reads the coin `name`: a triple, or a value."""
    return (name, zero, one)


def settle(field, name, side):
    """The field after a decision."""
    if not isinstance(field, tuple):
        return field
    if field[0] == name:
        return settle(field[1 + side], name, side)
    return (field[0], settle(field[1], name, side), settle(field[2], name, side))


def ask(state, which):
    """The tree of a field: a pair of trees, or an end `(value, state)` in a list."""
    field = state[which]
    if not isinstance(field, tuple):
        return [(field, state)]
    return tuple(ask(tuple(settle(f, field[0], side) for f in state), which) for side in (0, 1))


def bind(tree, after):
    return after(*tree[0]) if isinstance(tree, list) else (bind(tree[0], after), bind(tree[1], after))


def run(piece, state):
    """A piece is a value, `("t", p, q)` for a toss, or `(field, p, q)`."""
    if isinstance(piece, bool):
        return [(piece, state)]
    if piece[0] == "t":
        return (run(piece[1], state), run(piece[2], state))
    return bind(ask(state, piece[0]), lambda value, after: run(piece[1 + value], after))


def seen(piece, word, state, shown=()):
    """What a client sees: the shape of the tree, and the values at its ends."""
    if not word:
        return shown
    step = run(piece, state) if word[0] == RUN else ask(state, word[0])
    return bind(step, lambda value, after: [seen(piece, word[1:], after, shown + (value,))]
                if len(word) == 1 else seen(piece, word[1:], after, shown + (value,)))


def pieces(depth, values):
    """All pieces up to a depth."""
    found = list(values)
    for _ in range(depth):
        found = list(values) + [(kind, p, q) for kind in ("t", X1, X2) for p, q in itertools.product(found, repeat=2)]
    return found


def pairs_apart(env, candidates, tests):
    """Pieces that agree in the tests, but not in `y` and `2y`."""
    groups = defaultdict(dict)
    for piece in candidates:
        key = tuple(seen(piece, word, env) for word in tests)
        groups[repr(key)].setdefault(repr([seen(piece, word, env) for word in GOAL]), piece)
    return len(groups), [list(group.values())[:2] for group in groups.values() if len(group) > 1]


C, D, E = "c", "d", "e"
MUTUAL = {
    "one coin twice": (coin(C), coin(C)),
    "opposites": (coin(C), coin(C, True, False)),
    "hidden": (coin(C, True, True), coin(C, True, True)),
    "two coins, read crosswise": ((C, coin(D), coin(D, True, False)), (D, coin(C, False, False), coin(C))),
    "one of them hidden": (coin(C), coin(C, True, True)),
}
ONE_WAY = {
    "x1 has a coin more": ((C, coin(D), coin(D)), coin(C)),
    "the same, x2 hidden": ((C, coin(D), coin(D)), coin(C, True, True)),
    "on one side only": ((C, False, coin(D)), coin(C)),
    "x2 has three ends": ((C, coin(D), (E, True, True)), (C, True, (E, True, True))),
    "x1 begins with its own": ((D, coin(C), coin(C)), coin(C)),
}


def main():
    small, wide = pieces(2, (False, True)), pieces(3, (True,))
    bad = 0
    for title, envs in (("each settles the other", MUTUAL), ("only x1 settles x2", ONE_WAY)):
        for name, env in envs.items():
            for after in _ends(ask(env, X1)):
                assert not isinstance(after[X2], tuple), "x1 has to settle x2"
            assert title[0] == "o" or all(not isinstance(after[X1], tuple) for after in _ends(ask(env, X2)))
            row = []
            for candidates in (small, wide):
                groups, found = pairs_apart(env, candidates, list(SIX.values()))
                bad += len(found)
                row.append(f"{len(candidates)} pieces, {groups} classes, {len(found)} pairs")
            print(f"{title}: {name}: " + "; ".join(row))
    print("controls, with one test left out (pairs of small pieces that then differ in y or 2y):")
    kept = {}
    for left in SIX:
        tests = [word for name, word in SIX.items() if name != left]
        kept[left] = [len(pairs_apart(envs[name], small, tests)[1]) for envs in (MUTUAL, ONE_WAY) for name in envs]
        print(f"  without {left}: {kept[left]}")
    assert any(kept["yy"]), "the search has to see something without yy"
    assert bad == 0, "nine tests don't decide"
    print("no pair found")


def _ends(tree):
    return [tree[0][1]] if isinstance(tree, list) else _ends(tree[0]) + _ends(tree[1])


if __name__ == "__main__":
    sys.exit(main())
