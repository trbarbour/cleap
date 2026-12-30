#!/usr/bin/env python3
"""Step REP170: lists of binary rows that look the same on every few columns, by complete enumeration.

For each number of columns and rows this program sorts all lists of rows (with repeats, without order) by what they show on
each choice of `t` columns, and prints how many lists there are, how many share their views with another one, and whether
that agrees with the bound: fewer than 2^t rows are determined. It shares no code with Lean.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb


def confused(columns: int, rows: int, t: int) -> tuple[int, int]:
    """All lists of `rows` rows, and how many of them another list has the same views as."""
    assert 0 <= t <= columns
    choices = list(combinations(range(columns), t))
    seen: Counter[tuple[tuple[int, ...], ...]] = Counter()
    for some in combinations_with_replacement(range(1 << columns), rows):
        seen[tuple(tuple(sorted(sum((r >> c & 1) << i for i, c in enumerate(s)) for r in some)) for s in choices)] += 1
    total = sum(seen.values())
    assert total == comb((1 << columns) + rows - 1, rows)
    return total, sum(n for n in seen.values() if n > 1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true", help="also seven and eight rows on four columns (ten seconds)")
    cases = [(3, 1, 1), (3, 2, 1), (3, 3, 2), (3, 4, 2), (4, 3, 2), (4, 4, 2), (4, 4, 3), (5, 4, 3)]
    if parser.parse_args().long:
        cases += [(4, 7, 3), (4, 8, 3)]
    print("columns rows  t    lists  confused")
    for columns, rows, t in cases:
        total, bad = confused(columns, rows, t)
        assert (bad == 0) == (rows < 2**t or t == columns), (columns, rows, t, bad)
        print(f"{columns:7} {rows:4} {t:2} {total:8} {bad:9}")


if __name__ == "__main__":
    main()
