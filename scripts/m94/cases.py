#!/usr/bin/env python3
"""Step M94: the streams for `m94`, as PROTOCOL.md describes them.

    cases.py DIR

A line: the name, the unknowns, the number of rows at the start, all rows in the order in which they come, and the class of each added row."""
import importlib.util
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
Row = tuple[list[int], int]


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def line(name: str, n: int, start: int, rows: list[Row], classes: list[str]) -> str:
    assert len(rows) == start + len(classes)
    return f"{name}\t{n}\t{start}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}\t{','.join(classes)}\n"


def added(i: int, rs: list[Any], raw: Iterator[int]) -> list[tuple[str, Row]]:
    guards: list[Row] = rs[i].guards

    def below(n: int) -> int:
        return int(next(raw) - 1) % n

    def pick() -> Row:
        return guards[below(len(guards))]

    (a, j), f = pick(), 1 + below(3)
    (b, k), (c, l), (d, m), (e, o) = pick(), pick(), pick(), pick()
    later = [r for r in [*rs[i + 1:], *rs[:i]] if r.unknowns == rs[i].unknowns]
    other: Row = later[0].guards[below(len(later[0].guards))] if later else pick()
    out: list[tuple[str, Row]] = [("repeat", ([f * x for x in a], f * j)), ("weaker", (b, k - 1 - below(2))), ("sum", ([x + y for x, y in zip(c, d, strict=True)], l + m)),
                                  ("stronger", (e, o + 1 + below(2))), ("new", other)]
    return [out.pop(below(len(out))) for _ in range(5)]


def main() -> None:
    m35 = load("m35", "cases")
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    drawn: dict[str, list[Any]] = m35.requests()
    raw = m35.draws(94)
    for name in m35.FILES:
        rs = drawn[name]
        (out / f"{name}.grow").write_text("".join(line(r.name, r.unknowns, 2, r.guards, ["row"] * (len(r.guards) - 2)) for r in rs if len(r.guards) > 2))
        text = []
        for i, r in enumerate(rs):
            more = added(i, rs, raw)
            text.append(line(r.name, r.unknowns, len(r.guards), [*r.guards, *(row for _, row in more)], [c for c, _ in more]))
        (out / f"{name}.retry").write_text("".join(text))
        print(f"{name}: {len(rs)} requests")


if __name__ == "__main__":
    main()
