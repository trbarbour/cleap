#!/usr/bin/env python3
"""Step M34: more requests for `m34`, in the form of `scripts/m30/cases.py`.

    cases.py DIR

  new      10,000 systems drawn as set E is, from another seed (H)
  small    10,000 with 2 or 3 unknowns, 3 or 4 guards, coefficients from -5 to 5 and constants from -10 to 10 (I)
  coupled  5,000 with 3 or 4 unknowns, coefficients from -5 to 5, one equation (two guards) and 3 or 4 other guards (J)
  wider    3,000 with 3 to 5 unknowns, 4 to 7 guards, coefficients from -9 to 9 and constants from -40 to 40 (K)

The seeds and shapes were fixed after the finder, and the finder wasn't changed for them."""
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m26")]

from check import draws  # noqa: E402
from manifest import Row  # noqa: E402


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]

    def line(self) -> str:
        return f"{self.name}\tany\t{self.unknowns}\t{';'.join(f'{",".join(map(str, cs))}:{k}' for cs, k in self.guards)}\n"


class Shape(NamedTuple):
    letter: str
    seed: int
    systems: int
    unknowns: tuple[int, int]
    guards: tuple[int, int]
    c: int
    k: int
    equations: int = 0


SHAPES = {"new": Shape("H", 34, 10000, (3, 5), (4, 7), 2, 3), "small": Shape("I", 35, 10000, (2, 3), (3, 4), 5, 10),
          "coupled": Shape("J", 36, 5000, (3, 4), (3, 4), 5, 10, 1), "wider": Shape("K", 37, 3000, (3, 5), (4, 7), 9, 40)}


def draw(s: Shape) -> Iterator[Request]:
    raw = draws(s.seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + (next(raw) - 1) % (hi - lo + 1)

    for i in range(s.systems):
        n, m = rnd(*s.unknowns), rnd(*s.guards)
        rows = [([rnd(-s.c, s.c) for _ in range(n)], rnd(-s.k, s.k)) for _ in range(m + s.equations)]
        yield Request(f"{s.letter}:{i}", n, rows + [([-c for c in cs], -k) for cs, k in rows[m:]])


def main() -> None:
    out = Path(sys.argv[1])
    for name, shape in SHAPES.items():
        requests = list(draw(shape))
        (out / f"{name}.in").write_text("".join(r.line() for r in requests))
        print(f"{name}: {len(requests)} requests")


if __name__ == "__main__":
    main()
