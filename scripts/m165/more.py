#!/usr/bin/env python3
"""Step M165: more requests, made as step M159's `made.py` makes them.

    more.py large|new OUT

`large` goes on where step M159 ended, up to where Lean's ordinary limits stop a command. `new` has other sizes and seeds, which nothing had seen before the plan was fixed."""
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / "../m159"), str(HERE / "../m121")]
import made  # noqa: E402

BAKERIES = {"large": [(120, 24, 41), (140, 24, 44), (148, 24, 45), (160, 24, 42)], "new": [(48, 20, 51), (66, 12, 52), (88, 24, 53)]}
SLOTS = {"large": [9, 10], "new": []}
DENSE = {"large": [(160, 100)], "new": [(28, 100), (56, 50), (56, 5), (76, 100)]}


def main() -> None:
    which = sys.argv[1]
    rng = random.Random(f"m165 {which}")
    out = [made.bakery(*b) for b in BAKERIES[which]] + [made.exams(s) for s in SLOTS[which]]
    out += [made.request(f"dense-{n}-{share}", made.dense(rng, n, share, 20)) for n, share in DENSE[which]]
    Path(sys.argv[2]).write_text("".join(line + "\n" for line in out), encoding="utf-8")


if __name__ == "__main__":
    main()
