#!/usr/bin/env python3
"""Step CA38A: the requests of the comparison (doc/reports/REPORT-CA38A.md). This file was committed and pushed before anything was timed.

    python3 agda/ca38a/cases.py <training|test>      prints the requests of a set, one on each line

A request has x up to b, y up to x and z up to c, asks for x + 2y + 3z + 1 = t and has up to three statements about x and y. A kind of 1 to 7 stands
for: x is u, x isn't u, y is u, y isn't u, y is x less u, y isn't x less u, (x, y) isn't (u, v). No request is dropped for its time or its reply.
"""
import sys
from collections.abc import Callable
from random import Random
from typing import Final, NamedTuple

SEEDS: Final = {"training": 38_001, "test": 38_002}
EACH: Final = 20                                         # requests of each group
ENOUGH, BUDGET = 1000, 1000                              # fuel for everything; what the solver may spend, as in CA37Q

Said = tuple[tuple[int, int, int], ...]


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


def statements(r: Random, b: int, most: int = 3) -> Said:
    """Mostly what names or one guard can say, but nothing is promised"""
    said = []
    for _ in range(r.randint(1, most)):
        u, kind = r.randint(0, b), r.choice((1, 2, 2, 3, 4, 5, 6, 7, 7, 7, 7))
        said.append((kind, b if kind == 4 and r.random() < 0.8 else u, r.randint(0, u) if kind == 7 else 0))
    return tuple(said)


def mild(r: Random, b: int) -> Said:
    """One statement that takes little away"""
    u = r.randint(0, b)
    return (r.choice(((2, u, 0), (7, u, r.randint(0, u)), (4, b, 0))),)


def edge(r: Random) -> Case:
    b, c = r.randint(3, 26), r.choice((15, 16, 17))
    return Case("edge", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, mild(r, b))


def dense(r: Random) -> Case:
    """Every pair that is left has one z, or none because of the remainder by 3"""
    b = r.randint(4, 18)
    c = r.randint(b, b + 16)
    return Case("dense", b, r.randint(3 * b + 1, 3 * c + 1), c, BUDGET, ENOUGH, mild(r, b))


def forced(r: Random) -> Case:
    """The target is near one end, so few pairs can reach it"""
    b, c = r.randint(6, 34), r.choice((0, 1, 2, 4, 8, 12, 18))
    return Case("forced", b, r.choice((r.randint(1, 6), top(b, c) - r.randint(0, 5))), c, BUDGET, ENOUGH, mild(r, b))


def large(r: Random) -> Case:
    """x's bound squared times z's bound is over 12,000, which CA37Q left out"""
    while True:
        b, c = r.randint(12, 40), r.randint(8, 90)
        if 12_000 < b * b * c <= 48_000:
            return Case("large", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, mild(r, b))


def contradiction(r: Random) -> Case:
    """Meant as contradictions, and the first three kinds are. The fourth one leaves y = 0 where x is at most u. That was found in review, after the
    timing, so the frozen requests stay as they were. `run.py table` shows the two sorts apart."""
    b, c = r.randint(3, 30), r.randint(0, 40)
    u = r.randint(0, b - 1)
    said: Said = r.choice((((1, u, 0), (1, b, 0)), ((1, u, 0), (2, u, 0)), ((3, u, 0), (4, u, 0)), ((5, u, 0), (6, u, 0))))
    return Case("contradiction", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, said)


def unsupported(r: Random) -> Case:
    """Two exclusions or a value of y, which one guard seldom says"""
    b, c = r.randint(3, 30), r.randint(0, 40)
    u, w = r.randint(2, b), r.randint(2, b)
    said: Said = r.choice((((7, u, 1), (7, w, 0)), ((3, r.randint(1, b - 1), 0),), ((4, r.randint(1, b - 2), 0),)))
    return Case("unsupported", b, r.randint(0, top(b, c)), c, BUDGET, ENOUGH, said)


def small_fuel(r: Random) -> Case:
    b, c = r.randint(3, 20), r.randint(0, 40)
    return Case("small fuel", b, r.randint(0, top(b, c)), c, BUDGET, r.randint(0, 2 * b + c - 1), mild(r, b))


def small_budget(r: Random) -> Case:
    b, c = r.randint(3, 20), r.randint(0, 40)
    return Case("small budget", b, r.randint(0, top(b, c)), c, r.choice((0, 1, 2, 4, 8, 16, 32)), ENOUGH, mild(r, b))


def mixed(r: Random) -> Case:
    b, c = r.randint(0, 24), r.choice((0, 1, 2, 4, 7, 11, 15, 22, 32, 45))
    return Case("mixed", b, r.randint(0, top(b, c) + 1), c, BUDGET, ENOUGH, statements(r, b))


GROUPS: Final[tuple[Callable[[Random], Case], ...]] = (edge, dense, forced, large, contradiction, unsupported, small_fuel, small_budget, mixed)


def cases(which: str) -> list[Case]:
    """Each group has a seed of its own, so a change of one leaves the others."""
    return [make(r) for i, make in enumerate(GROUPS) for r in [Random(SEEDS[which] * 100 + i)] for _ in range(EACH)]


if __name__ == "__main__":
    if sys.argv[1:] not in [[which] for which in SEEDS]:
        sys.exit(__doc__)
    print(*cases(sys.argv[1]), sep="\n")
