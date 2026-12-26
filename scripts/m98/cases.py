#!/usr/bin/env python3
"""Step M98: the requests for `m98`, as PROTOCOL.md describes them: step M70's sets, and boxes.

    cases.py DIR"""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZES = (2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000)


def boxes(q: int, m: int, k: int) -> str:
    """The unknowns are a_1, ..., a_m, t."""
    rows = [",".join([str(q)] * m + [str(-q)]) + f":{k}", ",".join([str(-q)] * m + [str(q)]) + f":{1 - q}"]
    return f"boxes-{q}-{m}-{k}\tany\t{m + 1}\t{';'.join(rows)}\n"


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(HERE.parent / "m70" / "cases.py"), str(out)], check=True)
    lines = [boxes(q, m, k) for q in SIZES for m in (1, 2, 3) for k in (0, 1)]
    (out / "boxes.in").write_text("".join(lines))
    print(f"boxes: {len(lines)} requests")


if __name__ == "__main__":
    main()
