#!/usr/bin/env python3
"""Step M30: the requests of the measurement, as files for `m30`.

    cases.py DIR

  known       every request that step M23 was measured on: the 900 with a value (`scripts/m15/residual.tsv`), and those for any value
              (`scripts/m17/outcomes.tsv`), among them the 562 of set E
  permuted    the 562 with their guards reversed (`-rev`), rotated by one (`-rot`), and with their unknowns reversed (`-unk`)
  neighbours  the 562 with one guard loosened by one (`-loose<i>`) or tightened by one (`-tight<i>`)
  fresh       10,000 systems drawn as set E is, from another seed (F)
  wide        2,000 of the same shape with coefficients from -5 to 5 and constants from -20 to 20 (G)

The finder was designed while looking at set E, so only `fresh`, `wide` and the values of `known` say how it does elsewhere."""
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m26"))
from check import draws, systems  # noqa: E402
from manifest import Row, module  # noqa: E402

FILES = ("known", "permuted", "neighbours", "fresh", "wide")


class Request(NamedTuple):
    name: str
    value: int | None
    unknowns: int
    guards: list[Row]

    def rows(self) -> list[Row]:
        """The guards, then the innermost unknown at most and at least the value."""
        if self.value is None:
            return self.guards
        one = [int(j == 0) for j in range(self.unknowns)]
        return [*self.guards, (one, -self.value), ([-c for c in one], self.value)]

    def line(self) -> str:
        text = ";".join(f"{','.join(map(str, cs))}:{k}" for cs, k in self.guards)
        return f"{self.name}\t{'any' if self.value is None else self.value}\t{self.unknowns}\t{text}\n"


def like_e(name: str, seed: int, count: int, c: int, k: int) -> Iterator[Request]:
    """Systems with 3 to 5 unknowns and 4 to 7 guards, drawn as `systems` of step M26 draws set E."""
    raw = draws(seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + (next(raw) - 1) % (hi - lo + 1)

    for i in range(count):
        n, m = rnd(3, 5), rnd(4, 7)
        guards = []
        for _ in range(m):
            cs = [rnd(-c, c) for _ in range(n)]
            guards.append((cs[::-1], rnd(-k, k)))
        yield Request(f"{name}:{i}", None, n, guards[::-1])


def known() -> Iterator[Request]:
    m25 = module(HERE / "../m25/propose.py")
    drawn = {name: m25.draw(*recipe) for name, recipe in m25.RECIPES.items()} | {"E": systems()}
    for path, wanted in ((HERE / "../m15/residual.tsv", None), (HERE / "../m17/outcomes.tsv", "any")):
        for text in path.open():
            name, value, *_ = text.split("\t")
            if wanted in (None, value):
                n, guards = drawn[name[0]][int(name[2:])]
                yield Request(name, None if value == "any" else int(value), n, guards)


def files() -> dict[str, list[Request]]:
    old = list(known())
    e = [r for r in old if r.name[0] == "E"]
    permuted = [r._replace(name=r.name + tag, guards=guards) for r in e for tag, guards in (
        ("-rev", r.guards[::-1]), ("-rot", r.guards[1:] + r.guards[:1]), ("-unk", [(cs[::-1], k) for cs, k in r.guards]))]
    neighbours = [r._replace(name=f"{r.name}-{tag}{i}", guards=[(cs, k + step * (i == j)) for j, (cs, k) in enumerate(r.guards)])
                  for r in e for i in range(len(r.guards)) for tag, step in (("loose", -1), ("tight", 1))]
    return dict(zip(FILES, (old, permuted, neighbours, list(like_e("F", 18, 10000, 2, 3)), list(like_e("G", 19, 2000, 5, 20)))))


def main() -> None:
    out = Path(sys.argv[1])
    for name, requests in files().items():
        assert len({(r.name, r.value) for r in requests}) == len(requests), name
        (out / f"{name}.in").write_text("".join(r.line() for r in requests))
        print(f"{name}: {len(requests)} requests")


if __name__ == "__main__":
    main()
