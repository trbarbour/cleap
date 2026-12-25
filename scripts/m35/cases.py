#!/usr/bin/env python3
"""Step M35: the requests of the measurement, as files for `m35`.

    cases.py DIR

  known       the systems of the 58 requests in `scripts/m25/certificates.tsv`, each once and without the requested value; 45 of the requests
              are `unbounded`: they have an unknown without a bound
  fresh       2,000 systems with 3 to 5 unknowns and 4 to 7 guards, coefficients from -2 to 2 and constants from -3 to 3 (L)
  unit        2,000 of the same shape with coefficients from -1 to 1 (M)
  sparse      2,000 with 4 to 6 unknowns and 5 to 9 guards, each with two or three coefficients of 1 or -1 (N)
  difference  1,000 of the same shape, each guard with one coefficient 1 and one -1 (O)

The seeds and shapes were fixed before the first run."""
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m25"), str(HERE.parent / "m26")]
import propose  # type: ignore[import-not-found]  # noqa: E402
from check import draws  # noqa: E402

Row = tuple[list[int], int]
FILES = ("known", "fresh", "unit", "sparse", "difference")


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]

    def line(self) -> str:
        return f"{self.name}\t{self.unknowns}\t{';'.join(f'{",".join(map(str, cs))}:{k}' for cs, k in self.guards)}\n"


class Hard(NamedTuple):
    request: Request
    value: int
    kind: str


def known() -> list[Hard]:
    drawn = {name: propose.draw(*recipe) for name, recipe in propose.RECIPES.items()}
    out: list[Hard] = []
    for text in (HERE.parent / "m25/certificates.tsv").read_text().splitlines():
        name, value, kind = text.split("\t")[:3]
        letter, index = name.split(":")
        n, guards = drawn[letter][int(index)]
        out.append(Hard(Request(name, n, guards), int(value), kind))
    return out


def dense(letter: str, seed: int, count: int, c: int) -> Iterator[Request]:
    raw = draws(seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(count):
        n, m = rnd(3, 5), rnd(4, 7)
        yield Request(f"{letter}:{i}", n, [([rnd(-c, c) for _ in range(n)], rnd(-3, 3)) for _ in range(m)])


def few(letter: str, seed: int, count: int, difference: bool) -> Iterator[Request]:
    raw = draws(seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(count):
        n, m = rnd(4, 6), rnd(5, 9)
        guards: list[Row] = []
        for _ in range(m):
            free, cs = list(range(n)), [0] * n
            for at in range(2 if difference else rnd(2, 3)):
                cs[free.pop(rnd(0, len(free) - 1))] = 1 - 2 * at if difference else 2 * rnd(0, 1) - 1
            guards.append((cs, rnd(-3, 3)))
        yield Request(f"{letter}:{i}", n, guards)


def requests() -> dict[str, list[Request]]:
    return {"known": list({h.request.name: h.request for h in known()}.values()), "fresh": list(dense("L", 38, 2000, 2)), "unit": list(dense("M", 39, 2000, 1)),
            "sparse": list(few("N", 40, 2000, False)), "difference": list(few("O", 41, 1000, True))}


def main() -> None:
    out = Path(sys.argv[1])
    for name, rs in requests().items():
        (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        print(f"{name}: {len(rs)} requests")


if __name__ == "__main__":
    main()
