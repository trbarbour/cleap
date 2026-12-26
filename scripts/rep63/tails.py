#!/usr/bin/env python3
"""Step REP63: the lists of tails for seven fields that are left, checked without Lean.

    python3 scripts/rep63/tails.py            check both lists in the test modules, and make the first again
    python3 scripts/rep63/tails.py --note     print the note's list for the module
    python3 scripts/rep63/tails.py --lean     print a list from the standard input for the module (output of cover.rs)

doc/TASK-LEAN-AFTER-811.md, doc/NOTE-SEVEN-FIELDS.md; results in doc/reports/REPORT-REP63.md. In a module the
digits 1 to 7 are the fields, a zero is between two tails, and the empty tail isn't written. This program shares no code
with Lean or cover.rs.
"""
from __future__ import annotations

import re
import sys
from itertools import chain, permutations
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parents[2]
FIELDS: Final = "1234567"
SMALLER: Final = 7 * 326 + 21 * 65 + 35 * 16 + 35 * 5 + 21 * 2 + 7 * 2 + 1

Demand = tuple[str, str]


def over(fields: str) -> list[str]:
    return ["".join(t) for n in range(len(fields) + 1) for t in permutations(fields, n)]


def demands(word: str) -> list[Demand]:
    return [(m, word.replace(m, "")) for m in FIELDS]


def module(name: str) -> list[str]:
    source = (ROOT / "Cleap" / "Tests" / name).read_text(encoding="utf-8")
    block = re.search(r"def numbers : List Nat := \[\n(.*?)\]\n", source, re.S)
    assert block is not None
    return ["", *chain.from_iterable(n.split("0") for n in re.findall(r"\d+", block.group(1)))]


def check(tails: list[str]) -> None:
    """Each demand is served, the empty tail is there, and no tail is there twice."""
    assert len(set(tails)) == len(tails) and "" in tails
    assert all(set(w) <= set(FIELDS) and len(set(w)) == len(w) for w in tails)
    served = set(chain.from_iterable(map(demands, tails)))
    assert served == {(m, u) for m in FIELDS for u in over(FIELDS.replace(m, ""))}
    assert all(any(m in w for w in tails) for m in FIELDS)


def note() -> list[str]:
    """The greedy list: always the first word in the order of the alphabet among those that serve the most open demands,
    then the later choices that aren't needed are left out, the last one first."""
    words = sorted(over(FIELDS))
    open_demands = {(m, u) for m in FIELDS for u in words if m not in u}
    chosen: list[str] = []
    for level in range(len(FIELDS), 0, -1):
        # The numbers only fall, so a word that is passed over at a level never comes back to it.
        for w in words:
            new = open_demands.intersection(demands(w))
            if len(new) == level:
                chosen.append(w)
                open_demands -= new
    assert not open_demands
    times: dict[Demand, int] = {}
    for d in chain.from_iterable(map(demands, chosen)):
        times[d] = times.get(d, 0) + 1
    kept: list[str] = []
    for w in reversed(chosen):
        if w and all(times[d] > 1 for d in demands(w)):
            for d in demands(w):
                times[d] -= 1
        else:
            kept.append(w)
    return sorted(kept, key=lambda w: int(w or "0"))


def lean(tails: list[str]) -> str:
    assert tails[0] == "" and all(tails[1:])
    lines: list[str] = []
    for w in tails[1:]:
        if lines and len(lines[-1]) + 1 + len(w) <= 110:
            lines[-1] += "0" + w
        else:
            lines.append(w)
    return ",\n".join("  " + line for line in lines)


def main() -> None:
    if "--note" in sys.argv[1:]:
        print(lean(note()))
        return
    if "--lean" in sys.argv[1:]:
        print(lean(["" if n == "0" else n for n in sys.stdin.read().split()]))
        return
    first = module("REP63Note.lean")
    check(first)
    assert first == note(), "not the list of the note's rule"
    print(f"the note's rule: {len(first)} tails, {len(first) + SMALLER} orders")
    best = module("REP63Best.lean")
    check(best)
    print(f"the shorter list: {len(best)} tails, {len(best) + SMALLER} orders")


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    main()
