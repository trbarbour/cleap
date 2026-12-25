#!/usr/bin/env python3
"""Step M33: the generated requests, as files for `m33`. PROTOCOL.md has the reasons, and was fixed before anything was timed.

    cases.py DIR

  narrow      1,000 systems of the shape of step M15's set A, from a new seed; for each any result, the value 0 and the value 3
  wide        500 systems with 5 to 8 unknowns and 6 to 12 guards; any result, and the value 3
  equalities  1,000 systems with 2 to 4 equations that share their unknowns, and up to 3 inequalities; any result, and the value 0
  neighbours  the first 300 systems of each of these three, with the constants moved just as far as a drawn point needs; any result, and the value
              at that point. Each of these requests has the answer "yes"
  permuted    the first 200 of each of the three, for any result: the guards reversed (`-rev`), rotated by one (`-rot`), the unknowns reversed (`-unk`)
  regression  the 562 requests of set E that the steps M17 to M31 were tuned on; any result

The generator is Python's own `random.Random` with the seeds below."""
import random
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
FILES = ("narrow", "wide", "equalities", "neighbours", "permuted", "regression")
FRESH = FILES[:3]


class Guard(NamedTuple):
    coeffs: list[int]
    equation: bool
    const: int

    def at(self, y: list[int]) -> int:
        return sum(c * x for c, x in zip(self.coeffs, y, strict=True)) + self.const

    def holds(self, y: list[int]) -> bool:
        return self.at(y) == 0 if self.equation else self.at(y) <= 0

    def moved(self, y: list[int]) -> "Guard":
        """The nearest guard that holds at `y`."""
        return self if self.holds(y) else self._replace(const=self.const - self.at(y))


class Request(NamedTuple):
    name: str
    value: int | None
    unknowns: int
    guards: list[Guard]

    def line(self) -> str:
        text = ";".join(f"{','.join(map(str, g.coeffs))}{'=' if g.equation else ':'}{g.const}" for g in self.guards)
        return f"{self.name}\t{'any' if self.value is None else self.value}\t{self.unknowns}\t{text}\n"

    def key(self) -> str:
        """As `Case.key` in Request.lean."""
        return f"{self.name}() {'any' if self.value is None else self.value}"

    def rows(self) -> list[tuple[list[int], int]]:
        """What both finders read: an equation as two rows, then the innermost unknown at most and at least the value."""
        out = []
        for g in self.guards:
            out.append((g.coeffs, g.const))
            if g.equation:
                out.append(([-c for c in g.coeffs], -g.const))
        if self.value is not None:
            one = [int(j == 0) for j in range(self.unknowns)]
            out += [(one, -self.value), ([-c for c in one], self.value)]
        return out


class Recipe(NamedTuple):
    seed: int
    count: int
    unknowns: tuple[int, int]
    equations: tuple[int, int]
    inequalities: tuple[int, int]
    coeffs: tuple[int, int]
    const: int
    values: tuple[int | None, ...]


RECIPES = {
    "narrow": Recipe(3301, 1000, (2, 4), (0, 0), (1, 5), (-3, 2), 9, (None, 0, 3)),
    "wide": Recipe(3302, 500, (5, 8), (0, 0), (6, 12), (-5, 5), 20, (None, 3)),
    "equalities": Recipe(3303, 1000, (2, 5), (2, 4), (0, 3), (-3, 3), 6, (None, 0)),
}


def systems(name: str) -> Iterator[tuple[int, list[Guard]]]:
    r = RECIPES[name]
    rnd = random.Random(r.seed)
    for _ in range(r.count):
        n = rnd.randint(*r.unknowns)
        kinds = [True] * rnd.randint(*r.equations) + [False] * rnd.randint(*r.inequalities)
        rnd.shuffle(kinds)
        yield n, [Guard([rnd.randint(*r.coeffs) for _ in range(n)], equation, rnd.randint(-r.const, r.const)) for equation in kinds]


def fresh(name: str) -> list[Request]:
    return [Request(f"{name}:{i}", v, n, gs) for i, (n, gs) in enumerate(systems(name)) for v in RECIPES[name].values]


def neighbours() -> Iterator[Request]:
    rnd = random.Random(3304)
    for name in FRESH:
        for i, (n, gs) in enumerate(systems(name)):
            if i < 300:
                y = [rnd.randint(0, 5) for _ in range(n)]
                for v in (None, y[0]):
                    yield Request(f"{name}:{i}-near", v, n, [g.moved(y) for g in gs])


def permuted() -> Iterator[Request]:
    for name in FRESH:
        for i, (n, gs) in enumerate(systems(name)):
            if i < 200:
                for tag, turned in (("rev", gs[::-1]), ("rot", gs[1:] + gs[:1]), ("unk", [g._replace(coeffs=g.coeffs[::-1]) for g in gs])):
                    yield Request(f"{name}:{i}-{tag}", None, n, turned)


def regression() -> Iterator[Request]:
    sys.path.insert(0, str(HERE.parent / "m26"))
    from check import systems as drawn  # type: ignore[import-not-found,unused-ignore]
    e = drawn()
    for text in (HERE / "../m17/outcomes.tsv").open():
        name, value, *_ = text.split("\t")
        if value == "any" and name[0] == "E":
            n, gs = e[int(name[2:])]
            yield Request(name, None, n, [Guard(cs, False, k) for cs, k in gs])


def files() -> dict[str, list[Request]]:
    return {name: fresh(name) for name in FRESH} | {"neighbours": list(neighbours()), "permuted": list(permuted()), "regression": list(regression())}


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name, requests in files().items():
        assert len({r.key() for r in requests}) == len(requests), name
        (out / f"{name}.in").write_text("".join(r.line() for r in requests))
        print(f"{name}: {len(requests)} requests")


if __name__ == "__main__":
    main()
