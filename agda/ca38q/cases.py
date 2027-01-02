#!/usr/bin/env python3
"""Step CA38Q: the requests of the comparison (doc/reports/REPORT-CA38Q.md). This file was committed and pushed before anything was timed.

    python3 agda/ca38q/cases.py      prints the requests, one on each line

A request has x up to b, y up to x and z up to c, asks for x + 2y + 3z + 1 = t and has up to four statements about x and y. A kind of 1 to 7 stands for:
x is u, x isn't u, y is u, y isn't u, y is x less u, y isn't x less u, (x, y) isn't (u, v). What a group is meant to be isn't promised, and no request is
dropped for its time or its reply.
"""
from collections.abc import Callable
from random import Random
from typing import Final, NamedTuple

SEED: Final = 38_003
EACH: Final = 15                                         # requests of each group
ENOUGH, BUDGET = 1000, 1000                              # fuel for everything; what the solver may spend, as in CA37Q

One = tuple[int, int, int]
Said = tuple[One, ...]


class Case(NamedTuple):
    group: str
    b: int
    t: int
    c: int
    budget: int
    fuel: int
    said: Said


def top(b: int, c: int) -> int:
    """The greatest sum"""
    return 3 * b + 3 * c + 1


def pair(r: Random, low: int, high: int) -> One:
    """An excluded pair with x from low to high, and y neither 0 nor x, so that names seldom do it"""
    x = r.randint(max(low, 2), max(high, 2))
    return 7, x, r.randint(1, x - 1)


def pairs(r: Random, n: int, low: int, high: int) -> Said:
    """n of them, all different"""
    got: list[One] = []
    while len(got) < n:
        one = pair(r, low, high)
        if one not in got:
            got.append(one)
    return tuple(got)


def bounds(r: Random) -> tuple[int, int]:
    return r.randint(4, 30), r.choice((0, 1, 2, 4, 8, 12, 15, 16, 20, 30, 45))


def two_early(r: Random) -> Case:
    b, c = bounds(r)
    return Case("two pairs, small x", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, pairs(r, 2, 2, 4))


def two_late(r: Random) -> Case:
    b, c = bounds(r)
    return Case("two pairs, large x", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, pairs(r, 2, b - 1, b))


def two_and_names(r: Random) -> Case:
    b, c = bounds(r)
    return Case("two pairs and names", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, (*pairs(r, 2, 2, b), (r.choice((2, 6)), r.randint(0, b), 0)))


def two_dense(r: Random) -> Case:
    """Every pair that is left has one z, or none because of the remainder by 3"""
    b = r.randint(4, 18)
    c = r.randint(b, b + 16)
    return Case("two pairs, dense answers", b, r.randint(3 * b + 1, 3 * c + 1), c, BUDGET, ENOUGH, pairs(r, 2, 2, b))


def two_forced(r: Random) -> Case:
    """The target is near one end, so few pairs can reach it"""
    b, c = r.randint(6, 34), r.choice((0, 1, 2, 4, 8, 12, 18))
    return Case("two pairs, forced target", b, r.choice((r.randint(1, 6), top(b, c) - r.randint(0, 5))), c, BUDGET, ENOUGH, pairs(r, 2, 2, b))


def two_large(r: Random) -> Case:
    while True:
        b, c = r.randint(12, 40), r.randint(8, 90)
        if 12_000 < b * b * c <= 48_000:
            return Case("two pairs, large", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, pairs(r, 2, 2, b))


def two_little_fuel(r: Random) -> Case:
    b, c = r.randint(4, 20), r.randint(0, 40)
    return Case("two pairs, little fuel", b, r.randint(0, top(b, c)), c, BUDGET, r.randint(0, 2 * b + c - 1), pairs(r, 2, 2, b))


def two_little_budget(r: Random) -> Case:
    b, c = r.randint(4, 20), r.randint(0, 40)
    return Case("two pairs, little budget", b, r.randint(0, top(b, c)), c, r.choice((0, 1, 2, 4, 8, 16, 32)), ENOUGH, pairs(r, 2, 2, b))


def three(r: Random) -> Case:
    b, c = r.randint(6, 30), r.randint(0, 45)
    return Case("three pairs", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, pairs(r, 3, 2, b))


def one_y(r: Random) -> Case:
    """Many pairs are unwanted, so many twos are tried"""
    b, c = r.randint(6, 30), r.randint(0, 45)
    return Case("y is or isn't u", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, ((r.choice((3, 4)), r.randint(1, b - 2), 0),))


def earlier(r: Random) -> Case:
    """What CA37Q supports: names, or one pair"""
    b, c = bounds(r)
    return Case("one pair or names", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, r.choice((pairs(r, 1, 2, b), ((2, r.randint(0, b), 0),))))


def mixed(r: Random) -> Case:
    b, c = r.randint(0, 24), r.choice((0, 1, 2, 4, 7, 11, 15, 22, 32, 45))
    said = [pair(r, 2, b) if r.random() < 0.6 else (r.randint(1, 6), r.randint(0, b), 0) for _ in range(r.randint(1, 4))]
    return Case("mixed", b, r.randint(0, top(b, c) + 1), c, BUDGET, ENOUGH, tuple(said))


GROUPS: Final[tuple[Callable[[Random], Case], ...]] = (two_early, two_late, two_and_names, two_dense, two_forced, two_large, two_little_fuel, two_little_budget,
                                                       three, one_y, earlier, mixed)


def cases() -> list[Case]:
    """Each group has a seed of its own, so a change of one leaves the others."""
    return [make(r) for i, make in enumerate(GROUPS) for r in [Random(SEED * 100 + i)] for _ in range(EACH)]


if __name__ == "__main__":
    print(*cases(), sep="\n")
