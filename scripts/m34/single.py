#!/usr/bin/env python3
"""Step M34: `single.py DIR` reads the runs of step M30's finder on both sides of every single split (DIR/single.out, from DIR/single.in of `summary.py`)
and prints, for each request, the splits after which both sides are excluded."""
import sys
from itertools import batched
from pathlib import Path


def main() -> None:
    enough: dict[str, list[str]] = {}
    lines = (t.split("\t") for t in (Path(sys.argv[1]) / "single.out").open())
    for low, high in batched(lines, 2):
        (name, place), other = low[0][:-1].split("@"), high[0][:-1]
        assert f"{name}@{place}" == other and low[0][-1] + high[0][-1] == "LR"
        enough.setdefault(name, [])
        if low[2] == high[2] == "excluded":
            enough[name].append(place)
    print("== one split, any unknown and any number up to 30: enough at (unknown, number)")
    for name, places in enough.items():
        print(f"  {name}:", " ".join(f"({p})" for p in places) or "none")


if __name__ == "__main__":
    main()
