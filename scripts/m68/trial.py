#!/usr/bin/env python3
"""Step M68 (doc/TASK-LEAN-AFTER-726.md): does a failure stay one when a row is added? Tried at random, for each rule of step M42. Outside the build and CI.

    scripts/m68/trial.py [SYSTEMS]    ten seconds for 25,000 systems

This is a model in Python of the drivers of steps M35 and M42, and not a proof. It showed which statements to prove: `M68Reuse.find_reuse` for `nothing` and
`M68Thin.thin_reuse` for `simple`. For the other rules but `pointwise` it is all the evidence that there is."""
import random
import sys
from collections.abc import Callable, Sequence
from itertools import permutations
from typing import NamedTuple

Row = tuple[tuple[int, ...], int]


class Rule(NamedTuple):
    alone: Callable[[Row], bool]
    implied: Callable[[Row, Row], bool]
    """Whether the second row follows from the first."""


def negative(r: Row) -> bool:
    return max(r[0]) <= 0 and r[1] <= 0


def stronger(s: Row, r: Row) -> bool:
    return s[0] == r[0] and r[1] <= s[1]


def above(s: Row, r: Row) -> bool:
    return all(a <= b for a, b in zip(r[0], s[0], strict=True)) and r[1] <= s[1]


RULES = {
    "nothing": Rule(lambda _: False, lambda *_: False),
    "duplicates": Rule(lambda _: False, lambda s, r: s == r),
    "weaker": Rule(lambda _: False, stronger),
    "natural": Rule(negative, lambda *_: False),
    "simple": Rule(negative, stronger),
    "pointwise": Rule(negative, above),
}


def clean(rule: Rule, rows: Sequence[Row]) -> list[Row]:
    out: list[Row] = []
    for r in reversed(rows):
        if not rule.alone(r) and not any(rule.implied(s, r) for s in out):
            out = [r, *(s for s in out if not rule.implied(r, s))]
    return out


def project(i: int, rows: list[Row]) -> list[Row] | None:
    if any(cs[i] not in (-1, 0, 1) for cs, _ in rows):
        return None
    free, uppers, lowers = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, 1, -1))
    return free + uppers + [(tuple(a + b for a, b in zip(l, u, strict=True)), j + k) for l, j in lowers for u, k in uppers]


def ends(rule: Rule, rows: list[Row], order: Sequence[int], names: list[int], limit: int) -> bool:
    if not order:
        return True
    left = project(names.index(order[0]), rows)
    return left is not None and len(left) <= limit and ends(rule, clean(rule, left), order[1:], [n for n in names if n != order[0]], limit)


def some(rule: Rule, rows: list[Row], n: int, limit: int) -> bool:
    return any(ends(rule, clean(rule, rows), order, list(range(n)), limit) for order in permutations(range(1, n)))


def main() -> None:
    pick = random.Random(5)
    failures = dict.fromkeys(RULES, 0)
    helped = dict.fromkeys(RULES, 0)
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 25_000):
        n = pick.choice((3, 4))
        numbers = pick.choice(((-2, -1, -1, 0, 0, 1, 1, 2), (-1, 0, 1), (-1, -1, 0, 1, 1)))

        def left() -> tuple[int, ...]:
            return tuple(pick.choice(numbers) for _ in range(n))

        rows = [(left(), pick.randint(-2, 2)) for _ in range(pick.randint(2, 6))]
        if pick.random() < 0.5:
            rows.append((rows[0][0], pick.randint(-2, 2)))
        more = [*rows, (left() if pick.random() < 0.6 else pick.choice(rows)[0], pick.randint(-3, 3))]
        pick.shuffle(more)
        limit = pick.choice((2, 3, 4, 6, 8, 12, 1000))
        for name, rule in RULES.items():
            if not some(rule, rows, n, limit):
                failures[name] += 1
                helped[name] += some(rule, more, n, limit)
    for name in RULES:
        print(f"{name}: {failures[name]} failures, and with a row more {helped[name]} of them have an order")


if __name__ == "__main__":
    main()
