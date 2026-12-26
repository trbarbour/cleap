#!/usr/bin/env python3
"""Step REP90: the list in Cleap/Tests/REP90Best.lean, checked without Lean and without the search.

    python3 scripts/rep90/check.py            check the list, and print the numbers of the report
    python3 scripts/rep90/check.py --tails    print the tails for scripts/rep79/local.rs

It makes all demands anew, by taking a field out of every tail that there is, and reads the module with the reader of step
REP63 (scripts/rep63/tails.py).
"""
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rep63"))
from tails import SMALLER, module  # noqa: E402

FIELDS = "1234567"
TURN = str.maketrans(FIELDS, "1724536")  # the symmetry of the start: 2, 7, 6 and 3 in a circle, and the tail reversed


def main() -> None:
    tails = module("REP90Best.lean")
    every = {"".join(t) for n in range(8) for t in permutations(FIELDS, n)}
    demands = {(m, w.replace(m, "")) for w in every for m in FIELDS}
    times = Counter((m, w.replace(m, "")) for w in tails for m in FIELDS)
    assert len(tails) == len(set(tails)) == 1994 and set(tails) <= every and "" in tails
    assert len(every) == 13700 and len(demands) == 13699 and set(times) == demands
    if "--tails" in sys.argv[1:]:
        print(" ".join(w or "0" for w in tails))
        return
    print(f"{len(tails)} tails, {len(tails) + SMALLER} orders, {len(demands)} demands, each served")
    print("demands by the number of tails that serve them:", dict(sorted(Counter(times.values()).items())))
    print("tails by length:", dict(sorted(Counter(map(len, tails)).items())))
    print("tails whose turned form is there too:", sum(w.translate(TURN)[::-1] in set(tails) for w in tails))


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    main()
