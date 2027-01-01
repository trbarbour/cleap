#!/usr/bin/env python3
"""Step M215: bakeries of 40 to 70 days, whose checks need about Lean's ordinary limit of heartbeats, as lines for Boundary.lean: days.py OUT"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m159"))
import made  # noqa: E402

if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(made.bakery(days, 12, 2150 + days) + "\n" for days in range(40, 71)), encoding="utf-8")
