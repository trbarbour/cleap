#!/usr/bin/env python3
"""REP27: which orders of demands tell two pieces apart, when the environment is a fixed pair of bits.

A model of its own, independent of the Lean development. A bit of the environment is a decision tree over two coins
that both bits share. A piece is a decision tree over the two bits and fresh coins. All coins have one place, so an
observation is the tree of choices with the values at its leaves. Two pieces that agree in the eight orders of the
theorem must agree in the other three that contain the result.

    python3 scripts/rep27/orders.py [environments] [seed]
"""
from __future__ import annotations

import itertools
import random
import sys
from collections.abc import Callable
from typing import NamedTuple

FALSE, TRUE = 0, 1


class Node(NamedTuple):
    """Ask for the variable `var`, and go on with `lo` if it's false and `hi` if it's true."""

    var: int
    lo: "Tree"
    hi: "Tree"


Tree = int | Node
Seen = tuple  # a value for each variable: False, True, or None if it hasn't been asked for
State = tuple[Seen, Seen]  # the coins of the environment, and its bits
Outcome = tuple
Rest = Callable[[int, State], Outcome]

COIN = 2  # in a piece: 0 and 1 are the bits of the environment
RESULT = 2  # in an order: 0 and 1 are the bits of the environment

EIGHT = [(2,), (2, 0), (2, 1), (0, 2), (1, 2), (0, 2, 1), (1, 2, 0), (0, 1, 2)]
OTHERS = [(1, 0, 2), (2, 0, 1), (2, 1, 0)]


def trees(variables: int, depth: int) -> list[Tree]:
    """All decision trees of at most this depth."""
    level: list[Tree] = [FALSE, TRUE]
    for _ in range(depth):
        level = [FALSE, TRUE] + [
            Node(v, lo, hi) for v in range(variables) for lo, hi in itertools.product(level, repeat=2)
        ]
    return level


def put(seen: Seen, at: int, value: int) -> Seen:
    return (*seen[:at], value, *seen[at + 1 :])


def choice(go: Callable[[int], Outcome]) -> Outcome:
    return ("?", go(FALSE), go(TRUE))


def bit(env: tuple[Tree, Tree], at: int, state: State, rest: Rest) -> Outcome:
    """Ask for a bit of the environment. It's computed once, and so is each coin."""

    def tree(t: Tree, state: State) -> Outcome:
        coins, bits = state
        if isinstance(t, int):
            return rest(t, (coins, put(bits, at, t)))
        if coins[t.var] is not None:
            return tree(t.hi if coins[t.var] else t.lo, state)
        return choice(lambda k: tree(t.hi if k else t.lo, (put(coins, t.var, k), bits)))

    known = state[1][at]
    return rest(known, state) if known is not None else tree(env[at], state)


def observe(env: tuple[Tree, Tree], piece: Tree, order: tuple[int, ...]) -> Outcome:
    """The tree of choices of a client that asks in this order, with the values at the leaves."""

    def run(p: Tree, state: State, rest: Rest) -> Outcome:
        if isinstance(p, int):
            return rest(p, state)
        if p.var == COIN:
            return choice(lambda k: run(p.hi if k else p.lo, state, rest))
        return bit(env, p.var, state, lambda k, s: run(p.hi if k else p.lo, s, rest))

    def ask(i: int, values: tuple[int, ...], state: State) -> Outcome:
        if i == len(order):
            return ("=", values)
        rest: Rest = lambda k, s: ask(i + 1, (*values, k), s)
        return run(piece, state, rest) if order[i] == RESULT else bit(env, order[i], state, rest)

    return ask(0, (), ((None, None), (None, None)))


def once(t: Tree, above: frozenset[int] = frozenset()) -> bool:
    """No coin is read twice on a path."""
    return isinstance(t, int) or (t.var not in above and all(once(s, above | {t.var}) for s in t[1:]))


def unused_field(pairs: list[tuple[Tree, Tree]]) -> int:
    """How many couples of pieces with at most one question, not `x2`, are told apart only by orders with `x2`."""
    pieces = trees(3, 1)
    pieces = [p for p in pieces if isinstance(p, int) or p.var != 1]
    orders = EIGHT + OTHERS
    count = 0
    for env in pairs:
        table = [[observe(env, p, g) for g in orders] for p in pieces]
        for a, b in itertools.combinations(table, 2):
            tells = [g for g, u, v in zip(orders, a, b, strict=True) if u != v]
            count += bool(tells) and all(1 in g for g in tells)
    return count


def main(environments: int, seed: int) -> int:
    # Controls of the model itself: a shared bit is computed once, and two coins aren't one.
    coin, other = Node(0, FALSE, TRUE), Node(1, FALSE, TRUE)
    assert observe((coin, coin), TRUE, (0, 1)) == ("?", ("=", (0, 0)), ("=", (1, 1)))
    assert observe((coin, other), TRUE, (0, 1)) != observe((coin, coin), TRUE, (0, 1))

    pieces = trees(3, 2)
    bits = [t for t in trees(2, 2) if once(t)]
    pairs = list(itertools.product(bits, repeat=2))
    chosen = random.Random(seed).sample(pairs, min(environments, len(pairs)))
    joined = wrong = 0
    alone: set[int] = set()  # the orders of the eight that tell two of these pieces apart alone
    for env in chosen:
        first: dict[tuple, tuple] = {}
        without: list[dict[tuple, Outcome]] = [{} for _ in EIGHT]
        for piece in pieces:
            key = tuple(observe(env, piece, g) for g in EIGHT)
            rest = tuple(observe(env, piece, g) for g in OTHERS)
            if key in first:
                joined += 1
                wrong += first[key] != rest
            else:
                first[key] = rest
            for i, seen in enumerate(without):
                if seen.setdefault(key[:i] + key[i + 1 :], key[i]) != key[i]:
                    alone.add(i)
    names = ["".join(("x1 ", "x2 ", "y ")[b] for b in EIGHT[i]).strip() for i in sorted(alone)]
    print(f"{len(pieces)} pieces, {len(chosen)} of {len(pairs)} environments, seed {seed}")
    print(f"{joined} comparisons with an earlier piece that agrees in the eight orders, {wrong} differ in another order")
    print(f"needed already among these pieces: {', '.join(names) or 'none'}")
    small = unused_field(pairs)
    print(f"pieces with one question that only an unused field tells apart, in all environments: {small}")
    return 1 if wrong or small else 0


if __name__ == "__main__":
    arguments = [int(a) for a in sys.argv[1:3]]
    sys.exit(main(*(arguments + [60, 1][len(arguments) :])))
