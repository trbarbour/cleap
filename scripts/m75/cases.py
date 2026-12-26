#!/usr/bin/env python3
"""Step M75: the requests, in the form of `scripts/m30/cases.py`.

    cases.py DIR

  old   step M51's sixteen files in one, each name with its file in front (DIR must have them already)
  held  3,000 new systems with 4 to 7 unknowns and 5 to 9 guards (seed 75), fixed before the first run"""
import importlib.util
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

FILES = ["known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider", "near", "small2", "coupled2", "wide2", "wider2", "near2",
         "crowded"]
HELD = m34.Shape("V", 75, 3000, (4, 7), (5, 9), 9, 40)


def main() -> None:
    out = Path(sys.argv[1])
    old: list[str] = []
    for name in FILES:
        for line in (out / f"{name}.in").open():
            fields = line.rstrip("\n").split("\t")
            assert len(fields) == 4, line
            # A few old requests ask for one value. Here all of them ask for any.
            old.append("\t".join([f"{name}/{fields[0]}/{fields[1]}", "any", *fields[2:]]) + "\n")
    held: list[str] = [r.line() for r in m34.draw(HELD)]
    for name, lines in {"old": old, "held": held}.items():
        assert len({t.split("\t")[0] for t in lines}) == len(lines), "a name twice"
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
