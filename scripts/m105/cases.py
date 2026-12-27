#!/usr/bin/env python3
"""Step M105: the streams for `m105`, as PROTOCOL.md describes them.

    cases.py DIR

A line: the name, the unknowns, the rows at the start, and the changes. A change is its class, `add`, `drop:PLACE` or `turn`, and all rows after it, with `@` between them."""
import importlib.util
import random
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
Row = tuple[tuple[int, ...], int]
Change = tuple[str, str, list[Row]]


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def show(rows: list[Row]) -> str:
    return ";".join(",".join(map(str, cs)) + f":{k}" for cs, k in rows)


def line(name: str, n: int, start: list[Row], changes: list[Change]) -> str:
    return "\t".join([name, str(n), show(start), *(f"{kind}@{how}@{show(rows)}" for kind, how, rows in changes)]) + "\n"


def edits(rows: list[Row], new: Row, pick: random.Random) -> list[Change]:
    out: list[Change] = []
    gone: Row | None = None
    kinds = ["stronger", "weaker", "order", "factor", "drop", "new"]
    pick.shuffle(kinds)
    for kind in kinds:
        at = pick.randrange(len(rows))
        cs, k = rows[at]
        how = "turn"
        if kind == "stronger":
            rows = [*rows[:at], (cs, k + pick.randint(1, 2)), *rows[at + 1:]]
        elif kind == "weaker":
            rows = [*rows[:at], (cs, k - pick.randint(1, 2)), *rows[at + 1:]]
        elif kind == "order":
            rows = pick.sample(rows, len(rows))
        elif kind == "factor":
            f = pick.randint(2, 3)
            rows = [*rows[:at], (tuple(f * c for c in cs), f * k), *rows[at + 1:]]
        elif kind == "drop":
            gone, how = rows[at], f"drop:{at}"
            rows = [*rows[:at], *rows[at + 1:]]
        else:
            how = "add"
            rows = [new, *rows]
        out.append((kind, how, rows))
    assert gone
    return [*out, ("back", "add", [gone, *rows])]


def main() -> None:
    m35 = load("m35", "cases")
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    drawn: dict[str, list[Any]] = m35.requests()
    pick = random.Random(105)
    for name in m35.FILES:
        rs = drawn[name]
        grow, edit = [], []
        for i, r in enumerate(rs):
            rows: list[Row] = [(tuple(cs), k) for cs, k in r.guards]
            if len(rows) > 2:
                grow.append(line(r.name, r.unknowns, rows[:2][::-1], [("row", "add", rows[:j][::-1]) for j in range(3, len(rows) + 1)]))
            later = next((q for q in [*rs[i + 1:], *rs[:i]] if q.unknowns == r.unknowns), r)
            cs, k = later.guards[pick.randrange(len(later.guards))]
            if len(rows) > 1:
                edit.append(line(r.name, r.unknowns, rows, edits(rows, (tuple(cs), k), pick)))
        (out / f"{name}.grow").write_text("".join(grow))
        (out / f"{name}.edit").write_text("".join(edit))
        print(f"{name}: {len(grow)} streams that grow, {len(edit)} with edits")


if __name__ == "__main__":
    main()
