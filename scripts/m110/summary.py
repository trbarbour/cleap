#!/usr/bin/env python3
"""Step M110: checks each step against the theorems, and counts the first steps over a limit.

    summary.py DIR"""
import sys
from itertools import groupby
from pathlib import Path
from typing import NamedTuple

SETS = {"short": 8, "long": 32, "wide": 8}


class Step(NamedTuple):
    request: str
    table: int
    denominator: int
    made: int
    after: int
    bound: int


def main() -> None:
    where = Path(sys.argv[1])
    for name, digits in SETS.items():
        steps = [Step(xs[0], *map(int, xs[1:])) for xs in (s.rstrip("\n").split("\t") for s in (where / f"{name}.out").open())]
        for s in steps:
            assert s.made <= s.bound <= 2 * s.table + 1 and s.after <= max(s.table, 2 * s.table + 2 - s.denominator), s
        runs = [list(g) for _, g in groupby(steps, key=lambda s: s.request)]
        requests = sum(1 for _ in (where / f"{name}.in").open())
        print(f"\n== {name}: {requests} requests, {len(runs)} with a step, {len(steps)} steps; longest table {max(s.after for s in steps)} digits; "
              f"steps with the denominator 1: {sum(s.denominator == 1 for s in steps)}; steps that make 2d + 1 digits: {sum(s.made == 2 * s.table + 1 for s in steps)}")
        for k in (2, 4, 8):
            limit = k * digits
            first = [s for s in (next((s for s in run if s.after > limit), None) for run in runs) if s]
            early = [run for run in runs if any(s.bound > limit for s in run)]
            needless = sum(all(s.after <= limit for s in run) for run in early)
            print(f"  limit {limit}: over it in {len(first)} runs; step M57's bound stops {len(early)}, {needless} of them needlessly")
            if first:
                made, after = sorted(s.made for s in first), sorted(s.after for s in first)
                print(f"    the first step over the limit makes: median {made[len(made) // 2]}, most {made[-1]}, over 2L in {sum(m > 2 * limit for m in made)}, 2L + 1 in "
                      f"{sum(m == 2 * limit + 1 for m in made)}; stays: median {after[len(after) // 2]}, most {after[-1]}")


if __name__ == "__main__":
    main()
