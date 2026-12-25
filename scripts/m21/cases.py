#!/usr/bin/env python3
"""Step M21: the tables of `Cleap/Bridge/M21Tests.lean`, from DIR/seek.

    cases.py DIR

`results`: every request with a result. `fractions`: those without one that have a solution in fractions, with the smallest denominator
(it needs the package z3-solver). The multipliers of the others are in `scripts/m15/supplied.tsv`."""
import sys
import textwrap
from pathlib import Path

import z3

from summary import Line, read, stored


def fraction(x: Line) -> tuple[list[int], int] | None:
    for d in range(1, 200):
        ys = [z3.Int(f"y{j}") for j in range(x.unknowns)]
        s = z3.Optimize()
        s.add(ys[0] == x.value * d, *[y >= 0 for y in ys], *[z3.Sum([c * y for c, y in zip(cs, ys)]) + d * k <= 0 for cs, k in x.guards])
        s.minimize(z3.Sum(ys))
        if s.check() == z3.sat:
            return [s.model().eval(y, True).as_long() for y in ys], d
    return None


def table(items: list[str]) -> str:
    return ",\n".join(textwrap.fill(i, 136, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False) for i in items)


def head(x: Line) -> str:
    return f'⟨"{x.system}", {x.value}, {x.unknowns}, {x.guards}, '


def main() -> None:
    seek, before = read(Path(sys.argv[1]) / "seek"), stored()
    print("def results : List Result := [\n" + table([
        head(x) + f"{x.numbers}, {x.side}, {x.work}, " + (f"some {before[x.system, x.value]}" if (x.system, x.value) in before else "none") + "⟩"
        for x in seek if x.numbers is not None]) + "]\n")
    print("def fractions : List Fraction := [\n" + table([
        head(x) + f"{f[0]}, {f[1]}⟩" for x in seek if x.numbers is None and (f := fraction(x)) is not None]) + "]")


main()
