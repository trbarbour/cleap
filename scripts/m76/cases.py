#!/usr/bin/env python3
"""Step M76: the requests for `m76`, as PROTOCOL.md describes them. Step M57's five files, and one of our own.

    cases.py DIR

  constants  1,400 systems with 2 to 4 unknowns, 3 to 6 guards, coefficients up to 9 and constants of up to 32, 60, 64, 66, 120, 128 or 130 binary digits"""
import importlib.util
import random
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m57cases", HERE.parent / "m57" / "cases.py")
assert spec and spec.loader
m57: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m57)

DIGITS = (32, 60, 64, 66, 120, 128, 130)


def constants() -> list[str]:
    rnd = random.Random(7601)
    out: list[str] = []
    for digits in DIGITS:
        top = 2 ** digits - 1
        for i in range(200):
            n = rnd.randint(2, 4)
            rows = [([rnd.randint(-9, 9) for _ in range(n)], rnd.randint(-top, top)) for _ in range(rnd.randint(3, 6))]
            out.append(m57.line(f"C:{digits}:{i}", None, n, rows))
    return out


def main() -> None:
    m57.main()
    lines = constants()
    (Path(sys.argv[1]) / "constants.in").write_text("".join(lines))
    print(f"constants: {len(lines)} requests")


if __name__ == "__main__":
    main()
