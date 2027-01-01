#!/usr/bin/env python3
"""Step M211: what the second reading costs, beside three queries that a person has written with everything in front.

python3 scripts/m211/by_hand.py DIR    # medians of four rounds, both commands; one process, nothing else running
"""

from __future__ import annotations

import dataclasses
import statistics
import sys
from pathlib import Path

from measure import QUERIES, Request, run

Y = "let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> (let y : N := z; "
BY_HAND = {
    "twice": f"{Y}Cleap.Std.add y y)",
    "two": f"{Y}let u : N := free; atom!(need ≤ u) &> atom!(u ≤ 4) &> (let w : N := u; Cleap.Std.add y w))",
    "both": f"({Y}Cleap.Std.add y y)) <|> ({Y}N.succ y))",
}


def main(directory: str) -> None:
    out = Path(directory).resolve()
    out.mkdir(parents=True, exist_ok=True)
    asked = []
    for name, body in BY_HAND.items():
        q = next(q for q in QUERIES if q.name == name)
        for need, value in ((5, None), (6, 8), (7, 4)):
            asked += [Request(x, need, value, True) for x in (q, dataclasses.replace(q, name=f"{name}_by_hand", body=body))]
    got = run(out, "by_hand", [(r, r.lean) for r in asked], 4)
    print("request | as written: #logic_neg_find, #m211_find | by hand: #logic_neg_find, #m211_find")
    for one, two in zip(got[::2], got[1::2], strict=True):
        line = [x["now"].splitlines()[-2] for x in (one, two)]
        assert line[0] == line[1], line
        print(" | ".join([one["key"], *(", ".join(f"{statistics.median(u) / 1000:.0f}" for u in x["us"]) for x in (one, two))]))


if __name__ == "__main__":
    main(*sys.argv[1:])
