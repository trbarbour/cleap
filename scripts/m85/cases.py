#!/usr/bin/env python3
"""Step M85: the requests, in the form of `scripts/m30/cases.py`.

    cases.py DIR

  small  400 new systems with 2 to 4 unknowns and 3 to 6 guards (seed 85), for the counts call by call
  held   3,000 new systems with 3 to 7 unknowns and 4 to 9 guards (seed 8500), for totals and times
  tens   200 new systems with coefficients up to 60 (seed 8585), for stops at the allowance for divisors

All were fixed before the first run."""
import importlib.util
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
sys.modules["m34cases"] = m34
spec.loader.exec_module(m34)

SETS = {
    "small": m34.Shape("W", 85, 400, (2, 4), (3, 6), 9, 40),
    "held": m34.Shape("X", 8500, 3000, (3, 7), (4, 9), 9, 40),
    "tens": m34.Shape("Y", 8585, 200, (2, 4), (3, 5), 60, 300),
}


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name, shape in SETS.items():
        lines: list[str] = [r.line() for r in m34.draw(shape)]
        assert len({t.split("\t")[0] for t in lines}) == len(lines), "a name twice"
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
