#!/usr/bin/env python3
"""Step M58: requests for `m58`, in the form of `scripts/m30/cases.py`.

    cases.py DIR training|unseen

PROTOCOL.md describes the sets. The two kinds have the same shapes and other seeds."""
import importlib.util
import random
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
sys.modules["m34cases"] = m34
spec.loader.exec_module(m34)

type Row = tuple[list[int], int]


def line(name: str, n: int, rows: list[Row]) -> str:
    return f"{name}\tany\t{n}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}\n"


def halves(rnd: random.Random, total: list[int], k: int) -> list[Row]:
    """Two rows with this sum, neither of which is a multiple of 2 throughout."""
    while True:
        p = [rnd.randint(-3, 3) for _ in total]
        q = [t - x for t, x in zip(total, p, strict=True)]
        u = rnd.randint(-9, 9)
        if any(x % 2 for x in p) and any(p) and any(q):
            return [(p, u), (q, k - u)]


def threeway(letter: str, seed: int, systems: int) -> Iterator[str]:
    """The sum d of three unknowns with signs has 2d = 2m + 1 only, but no guard says so by itself: each side is split between two guards. With one of them looser
    by 1 there is d = m or d = m + 1, so these neighbours may have a solution."""
    rnd = random.Random(seed)
    for i in range(systems):
        n = rnd.randint(3, 5)
        d = [0] * n
        for j in rnd.sample(range(n), 3):
            d[j] = rnd.choice((1, -1))
        m = rnd.randint(-6, 12)
        rows = halves(rnd, [2 * c for c in d], -(2 * m + 1)) + halves(rnd, [-2 * c for c in d], 2 * m + 1)
        rnd.shuffle(rows)
        yield line(f"{letter}:{i}", n, rows)
        j = rnd.randrange(4)
        yield line(f"{letter}:{i}+{j + 1}", n, [(cs, k - (g == j)) for g, (cs, k) in enumerate(rows)])


# name, letter, systems, unknowns, guards, coefficients, constants, equations
SHAPES = (("coupled", "J", 20000, (3, 4), (3, 4), 5, 10, 1), ("coupled5", "N", 10000, (4, 5), (4, 5), 5, 20, 1), ("wider", "K", 10000, (3, 5), (4, 7), 9, 40, 0),
          ("crowded", "T", 1000, (5, 7), (6, 9), 9, 40, 0))
SEEDS = {"training": 5800, "unseen": 5850}


def main() -> None:
    out, kind = Path(sys.argv[1]), sys.argv[2]
    seed = SEEDS[kind]
    mark = kind[0]
    sets = {name: [r.line() for r in m34.draw(m34.Shape(mark + letter, seed + i, *rest))] for i, (name, letter, *rest) in enumerate(SHAPES)}
    sets["threeway"] = list(threeway(mark + "D", seed + 9, 1000))
    for name, lines in sets.items():
        (out / f"{kind}-{name}.in").write_text("".join(lines))
        print(f"{kind}-{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
