#!/usr/bin/env python3
"""Step M51: more requests, in the form of `scripts/m30/cases.py`.

    cases.py DIR

  near2     neighbours of the five new draws of step M41 that only a tree excluded with 60 facts: one guard looser by 1 or by 3
  crowded   1,000 systems with 5 to 7 unknowns and 6 to 9 guards (T)

`crowded` was fixed before the first run (PROTOCOL.md). DIR must have step M41's files already."""
import importlib.util
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

FIVE = {"Q:6443": "coupled2", "Q:23542": "coupled2", "S:4669": "wider2", "S:5561": "wider2", "S:9715": "wider2"}
CROWDED = m34.Shape("T", 60, 1000, (5, 7), (6, 9), 9, 40)


def near2(out: Path) -> Iterator[str]:
    for wanted, file in FIVE.items():
        (line,) = [t for t in (out / f"{file}.in").open() if t.startswith(f"{wanted}\t")]
        name, value, n, guards = line.rstrip("\n").split("\t")
        assert value == "any"
        rows = [g.split(":") for g in guards.split(";")]
        for i in range(len(rows)):
            for step in (1, 3):
                moved = ";".join(f"{cs}:{int(k) - step * (i == j)}" for j, (cs, k) in enumerate(rows))
                yield f"{name}@{i + 1}-{step}\tany\t{n}\t{moved}\n"


def main() -> None:
    out = Path(sys.argv[1])
    for name, lines in {"near2": list(near2(out)), "crowded": [r.line() for r in m34.draw(CROWDED)]}.items():
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
