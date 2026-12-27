#!/usr/bin/env python3
"""Step M106: the requests for `m106`, as PROTOCOL.md describes them.

    cases.py DIR SEED

A line is a name, the number of unknowns, and the guards as `coefficients:constant`, each at most 0. The seed of the held-out sets is 1060. Seed 1 was for trying things out."""
import random
import sys
from collections.abc import Callable
from math import gcd
from pathlib import Path

Row = tuple[list[int], int]
Rows = list[Row]


def line(name: str, n: int, rows: Rows) -> str:
    return f"{name}\t{n}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}\n"


def primitive(rnd: random.Random, n: int, most: int) -> list[int]:
    while True:
        cs = [rnd.randint(-most, most) for _ in range(n)]
        if gcd(*cs) == 1:
            return cs


def system(rnd: random.Random, coeffs: Callable[[int], list[int]], constant: int) -> tuple[int, Rows]:
    """2 to 4 unknowns, up to 2 equations as two rows each, and inequalities up to 3 to 6 guards."""
    n, guards, equations = rnd.randint(2, 4), rnd.randint(3, 6), rnd.randint(0, 2)
    rows: Rows = []
    for i in range(guards):
        cs, k = coeffs(n), rnd.randint(-constant, constant)
        rows.append((cs, k))
        if i < equations:
            rows.append(([-c for c in cs], -k))
    return n, rows


def times(rnd: random.Random, row: Row, f: int) -> Row:
    """The row times `f`, with a constant that has the same whole solutions but isn't a multiple."""
    return [f * c for c in row[0]], f * row[1] - rnd.randrange(f)


def small(rnd: random.Random) -> tuple[int, Rows]:
    return system(rnd, lambda n: [rnd.randint(-5, 5) for _ in range(n)], 12)


def factor(rnd: random.Random) -> tuple[int, Rows]:
    n, rows = small(rnd)
    return n, [times(rnd, r, rnd.randint(2, 500)) for r in rows]


def modest(rnd: random.Random) -> tuple[int, Rows]:
    n, rows = small(rnd)
    return n, [times(rnd, r, rnd.randint(1, 12)) for r in rows]


def large(rnd: random.Random) -> tuple[int, Rows]:
    return system(rnd, lambda n: primitive(rnd, n, 500), 2000)


def mixed(rnd: random.Random) -> tuple[int, Rows]:
    """Rows with large coefficients and no common divisor, and among them rows with a large one."""
    n, rows = small(rnd)
    rows = [times(rnd, r, rnd.randint(2, 500)) for r in rows]
    for _ in range(rnd.randint(1, 2)):
        rows.insert(rnd.randint(0, len(rows)), (primitive(rnd, n, 500), rnd.randint(-2000, 0)))
    return n, rows


SETS: dict[str, tuple[Callable[[random.Random], tuple[int, Rows]], int]] = {
    "small": (small, 6000), "modest": (modest, 4000), "factor": (factor, 3000), "large": (large, 3000), "mixed": (mixed, 3000)}
FAMILY = (2, 3, 4, 6, 12, 60, 97, 1000, 1009, 10 ** 6, 10 ** 9 + 7, 10 ** 30, 10 ** 100)


def family(d: int) -> list[tuple[str, int, Rows]]:
    """`k ≤ d (t - a - b) ≤ d - 1` for k = 0, 1, d and d + 1, the unknowns in the order t, a, b."""
    return [(f"d{d if d < 10 ** 7 else f'~10^{len(str(d)) - 1}'}:{name}", 3, [([-d, d, d], k), ([d, -d, -d], 1 - d)])
            for name, k in (("0", 0), ("1", 1), ("d", d), ("d+1", d + 1))]


def main() -> None:
    out, seed = Path(sys.argv[1]), int(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for i, (name, (make, count)) in enumerate(SETS.items()):
        rnd = random.Random(1000 * seed + i)
        (out / f"{name}.in").write_text("".join(line(f"{name}:{j}", *make(rnd)) for j in range(count)))
    (out / "family.in").write_text("".join(line(*r) for d in FAMILY for r in family(d)))


if __name__ == "__main__":
    main()
