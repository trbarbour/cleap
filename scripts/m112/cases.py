#!/usr/bin/env python3
"""Step M112: the requests for `m112`: those of step M88, and of its four large sets every fifth.

    cases.py DIR"""
import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    subprocess.run([sys.executable, "-B", str(Path(__file__).resolve().parent.parent / "m88" / "cases.py"), sys.argv[1]], check=True)
    for name in ("fresh", "wide", "m45", "thousands"):
        path = Path(sys.argv[1]) / f"{name}.in"
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        path.write_text("".join(lines[::5]), encoding="utf-8")
        print(f"{name}: every fifth, {len(lines[::5])} requests")
