#!/usr/bin/env python3
"""Step M80: the requests held out, in the form of `scripts/m30/cases.py`.

    cases.py DIR

`crowded2` is 1,000 systems with 5 to 7 unknowns and 6 to 9 guards (V), fixed before the first run (PROTOCOL.md)."""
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

CROWDED2 = m34.Shape("V", 80, 1000, (5, 7), (6, 9), 9, 40)

if __name__ == "__main__":
    lines = [r.line() for r in m34.draw(CROWDED2)]
    (Path(sys.argv[1]) / "crowded2.in").write_text("".join(lines))
    print(f"crowded2: {len(lines)} requests")
