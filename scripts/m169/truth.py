#!/usr/bin/env python3
"""Step M169: which moments have a solution. Outside the kernel: a solution is checked here, and that there is none is what Z3 says.

    truth.py DIR    reads DIR/streams, writes DIR/truth.tsv.xz: for each stream a letter for each moment, `s` for a solution and `u` for none. Needs `pip install z3-solver`."""
import lzma
import multiprocessing
import sys
from pathlib import Path
from typing import Any

import z3  # type: ignore[import-untyped]

Row = tuple[tuple[int, ...], int]


def row(text: str) -> Row:
    cs, k = text.split(":")
    return tuple(map(int, cs.split(","))), int(k)


def holds(rows: list[Row], x: list[int]) -> bool:
    return min(x) >= 0 and all(sum(c * v for c, v in zip(cs, x, strict=True)) + k <= 0 for cs, k in rows)


def after(rows: list[Row], edit: str) -> list[Row]:
    match edit.split("@"):
        case [_, "add", r]:
            return [*rows, row(r)]
        case [_, "drop", i]:
            return [*rows[:int(i)], *rows[int(i) + 1:]]
        case [_, "put", i, r]:
            return [*rows[:int(i)], row(r), *rows[int(i) + 1:]]
    raise ValueError(edit)


def solve(n: int, rows: list[Row]) -> list[int] | None:
    solver: Any = z3.SolverFor("QF_LIA")
    xs = [z3.Int(f"x{i}") for i in range(n)]
    solver.add(*(x >= 0 for x in xs), *(z3.Sum([c * x for c, x in zip(cs, xs, strict=True)]) + k <= 0 for cs, k in rows))
    said = solver.check()
    assert said != z3.unknown
    if said == z3.unsat:
        return None
    model = solver.model()
    x = [model.eval(v, model_completion=True).as_long() for v in xs]
    assert holds(rows, x), "the solution is checked"
    return x


def stream(text: str) -> str:
    name, n, start, *edits = text.split("\t")
    rows = list(map(row, start.split(";")))
    x = solve(int(n), rows)
    said = "s" if x else "u"
    for edit in edits:
        before, rows = rows, after(rows, edit)
        if not (x and holds(rows, x)) and rows != before:
            x = solve(int(n), rows)
        said += "s" if x else "u"
    return f"{name}\t{said}"


def main() -> None:
    where = Path(sys.argv[1])
    with lzma.open(where / "truth.tsv.xz", "wt") as out, multiprocessing.Pool() as pool:
        for path in sorted((where / "streams").iterdir()):
            name, kind = path.name.split(".")
            for said in pool.imap(stream, path.read_text().splitlines(), 20):
                out.write(f"{name}\t{kind}\t{said}\n")


if __name__ == "__main__":
    main()
