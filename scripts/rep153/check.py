#!/usr/bin/env python3
"""Step REP153: a list of tails, checked without Lean and without the search.

    python3 scripts/rep153/check.py            check the list in Cleap/Tests/REP153Best.lean, and print the numbers of the report
    python3 scripts/rep153/check.py FILE...    check lists of the search instead
    python3 scripts/rep153/check.py --tails    print the tails of the module for scripts/rep79/local.rs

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


def check(name: str, tails: list[str]) -> None:
    every = {"".join(t) for n in range(8) for t in permutations(FIELDS, n)}
    demands = {(m, w.replace(m, "")) for w in every for m in FIELDS}
    times = Counter((m, w.replace(m, "")) for w in tails for m in FIELDS)
    assert len(every) == 13700 and len(demands) == 13699
    assert len(tails) == len(set(tails)) and set(tails) <= every and "" in tails and set(times) == demands, name
    print(f"{name}: {len(tails)} tails, {len(tails) + SMALLER} orders, {len(demands)} demands, each served")
    print("  demands by the number of tails that serve them:", dict(sorted(Counter(times.values()).items())))
    print("  tails by length:", dict(sorted(Counter(map(len, tails)).items())))
    alone = [w for w in tails if any(times[m, w.replace(m, "")] == 1 for m in FIELDS)]
    print("  tails that can be left out, one at a time:", sum(w != "" for w in tails) - sum(w != "" for w in alone))


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    given = sys.argv[1:]
    if given == ["--tails"]:
        print(" ".join(w or "0" for w in module("REP153Best.lean")))
    elif given:
        for file in given:
            check(Path(file).name, ["" if w == "0" else w for w in Path(file).read_text().split()])
    else:
        check("REP153Best.lean", module("REP153Best.lean"))
