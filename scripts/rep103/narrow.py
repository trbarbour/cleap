#!/usr/bin/env python3
"""Step REP103: in which environments can the count of the proof fail? It shares no code with Lean.

A field is a decision tree over shared coins: a value, or `(coin, tree for 0, tree for 1)`. All choices show the same
place, also those of a piece. `x1` settles `x2`, and may read coins of its own after that. Its value is fixed.

The proof needs this (`Wide` in Cleap/Bridge/REP103Shared.lean): ends of a piece after `x2` that look like the fields
from the start are, for each value of `x2`, at least as many as the runs of `x2`. This program looks for such ends that are
fewer, in all environments up to a size. It leaves out those that `wide_once` and `wide_even` settle.
"""

import itertools
from typing import Iterator, Optional, Union

Tree = Union[bool, tuple[int, "Tree", "Tree"]]
Shown = Union[bool, tuple["Shown", "Shown"]]
Shape = Optional[tuple[int, "Shape", "Shape"]]
Ends = tuple[int, int]

SHAPES: dict[str, Shape] = {
    "3": (0, None, (1, None, None)),
    "4, one second coin": (0, (1, None, None), (1, None, None)),
    "4, two second coins": (0, (1, None, None), (2, None, None)),
    "4, right": (0, None, (1, None, (2, None, None))),
    "4, left": (0, None, (1, (2, None, None), None)),
}


def settle(field: Tree, coin: int, side: int) -> Tree:
    """The field after a decision."""
    if isinstance(field, bool):
        return field
    if field[0] == coin:
        return settle(field[2] if side else field[1], coin, side)
    return (field[0], settle(field[1], coin, side), settle(field[2], coin, side))


def fill(shape: Shape, ends: Iterator[Tree]) -> Tree:
    if shape is None:
        return next(ends)
    left = fill(shape[1], ends)
    return (shape[0], left, fill(shape[2], ends))


def count(shape: Shape) -> int:
    return 1 if shape is None else count(shape[1]) + count(shape[2])


def environments() -> Iterator[tuple[str, Tree, Tree]]:
    """Pairs `x1`, `x2`. After each run of `x2` at most two further choices of `x1`, and three in all."""
    for name, shape in SHAPES.items():
        n = count(shape)
        for values in itertools.product((False, True), repeat=n):
            for more in itertools.product((0, 1, 2), repeat=n):
                even = all(len({m for m, v in zip(more, values) if v == w}) <= 1 for w in (False, True))
                if values[0] or even or sum(more) > 3:
                    continue
                coins = itertools.count(10)
                rests: list[Tree] = []
                for m in more:
                    rest: Tree = False
                    for _ in range(m):
                        rest = (next(coins), False, rest)
                    rests.append(rest)
                x2 = fill(shape, iter(values))
                label = f"{name}; values {values}; further choices of x1 {more}"
                yield label, fill(shape, iter(rests)), x2
                if name == "4, one second coin":  # x1 may read the two coins in the other order
                    yield label + "; other order", (1, (0, rests[0], rests[2]), (0, rests[1], rests[3])), x2


def both(x1: Tree, x2: Tree) -> Shown:
    """What a client sees of `x1` and then `x2`."""
    if isinstance(x1, bool):
        assert isinstance(x2, bool), "x1 settles x2"
        return x2
    left, right = (both(settle(x1, x1[0], side), settle(x2, x1[0], side)) for side in (0, 1))
    return (left, right)


def values_of(tree: Shown) -> list[bool]:
    return [tree] if isinstance(tree, bool) else values_of(tree[0]) + values_of(tree[1])


def begins(small: Shown, large: Shown) -> bool:
    if isinstance(small, bool):
        return True
    return not isinstance(large, bool) and begins(small[0], large[0]) and begins(small[1], large[1])


def after(tree: Shown, rest: Shown, value: bool) -> set[Ends]:
    """The numbers of ends for each value, if a piece that knows `x2` shows `tree`."""
    if set(values_of(tree)) != {value}:
        return set()

    def ends(n: int) -> Ends:
        return (0, n) if value else (n, 0)

    found = {ends(1)} if tree == rest else set()
    if begins(rest, tree):  # the piece reads x1 as well
        found.add(ends(len(values_of(tree))))
    if not isinstance(tree, bool):  # it tosses
        found |= {(a[0] + b[0], a[1] + b[1]) for a in after(tree[0], rest, value) for b in after(tree[1], rest, value)}
    return found


def tile(tree: Shown, x1: Tree, x2: Tree) -> set[Ends]:
    """The same for a piece in the middle of `x2`, or just after it."""
    if isinstance(x2, bool):
        return after(tree, both(x1, x2), x2)
    if isinstance(tree, bool):
        return set()
    left, right = (tile(tree[side], settle(x1, x2[0], side), settle(x2, x2[0], side)) for side in (0, 1))
    return {(a[0] + b[0], a[1] + b[1]) for a in left for b in right}


def states(x1: Tree, x2: Tree) -> Iterator[tuple[Tree, Tree]]:
    """After the first choice of `x2`, and all later ones."""
    if not isinstance(x2, bool):
        for side in (0, 1):
            state = settle(x1, x2[0], side), settle(x2, x2[0], side)
            yield state
            yield from states(*state)


def runs(x2: Tree) -> Ends:
    if isinstance(x2, bool):
        return (0, 1) if x2 else (1, 0)
    a, b = runs(x2[1]), runs(x2[2])
    return (a[0] + b[0], a[1] + b[1])


def narrow(x1: Tree, x2: Tree) -> bool:
    start, need = both(x1, x2), runs(x2)
    return any(a < need[0] or b < need[1] for state in states(x1, x2) for a, b in tile(start, *state))


def main() -> None:
    found = [(label, narrow(x1, x2)) for label, x1, x2 in environments()]
    left = [label for label, bad in found if bad]
    print(f"{len(found)} environments, {len(left)} in which the count can fail:")
    for label in left:
        print("  " + label)
    assert (len(found), len(left)) == (1161, 11), "the numbers of REPORT-REP103"


if __name__ == "__main__":
    main()
