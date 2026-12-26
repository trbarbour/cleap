#!/usr/bin/env python3
"""Step REP53: the 326 tails for six fields that are left, checked without Lean.

    python3 scripts/rep53/tails.py                          check the text in Cleap/Tests/REP53Six.lean
    python3 scripts/rep53/tails.py doc/NOTE-REP53.md        check the note, and that the module has the same text
    python3 scripts/rep53/tails.py --lean                   print the table for the module

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP53.md. This program shares no code with Lean. It counts how
often each word over five letters comes out when the sixth is erased. For a list of the least size that is once each.
"""
from __future__ import annotations

import re
import sys
from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parents[2]
LETTERS: Final = "abcdef"


def module_lines() -> list[str]:
    source = (ROOT / "Cleap" / "Tests" / "REP53Six.lean").read_text(encoding="utf-8")
    block = re.search(r"def text : List String := \[\n(.*?)\]\n", source, re.S)
    assert block is not None
    return re.findall(r'"([^"]*)"', block.group(1))


def note_lines(path: str) -> list[str]:
    block = re.search(r"```text\n(.*?)\n```", Path(path).read_text(encoding="utf-8"), re.S)
    assert block is not None
    return block.group(1).split("\n")


def words(lines: list[str]) -> list[str]:
    found = ["" if w == "epsilon" else w for line in lines for w in line.split()]
    assert all(set(w) <= set(LETTERS) and len(set(w)) == len(w) for w in found), "not a word"
    return found


def over(letters: str) -> list[str]:
    return ["".join(t) for n in range(len(letters) + 1) for t in permutations(letters, n)]


def faults(tails: list[str], letters: str) -> list[tuple[str, str, int]]:
    """The words that don't come out exactly once when a letter is erased, with the letter and the number."""
    found: list[tuple[str, str, int]] = []
    for m in letters:
        counts = Counter(w.replace(m, "") for w in tails)
        found += [(m, u, counts[u]) for u in over(letters.replace(m, "")) if counts[u] != 1]
        found += [(m, u, n) for u, n in counts.items() if len(set(u)) != len(u)]
        if not any(m in w for w in tails):
            found.append((m, m, 0))
    return found


def five() -> list[str]:
    """The tails of step REP46 for five fields, from the review."""
    review = (ROOT / "doc" / "REVIEW-LEAN-AFTER-726.md").read_text(encoding="utf-8")
    row = re.search(r"^\| 5 \| ([a-e ]+) \|$", review, re.M)
    assert row is not None
    return ["", *row.group(1).split()]


def print_table(lines: list[str]) -> None:
    rows: list[str] = []
    for line in lines:
        parts = ("[" + ", ".join("[" + ", ".join(w) + "]" for w in words([line])) + "]").split(" ")
        out, now = [], " "
        for part in parts:
            if len(now) + 1 + len(part) > 117:
                out.append(now)
                now = "   "
            now += " " + part
        rows.append("\n".join([*out, now]))
    print("def table : List (List (List (Fin 6))) := [\n" + ",\n".join(rows) + "]")


def main() -> None:
    lines = module_lines()
    if "--lean" in sys.argv:
        print_table(lines)
        return
    if len(sys.argv) > 1:
        assert note_lines(sys.argv[1]) == lines, "the module has another text"
        print("the note and the module have the same text")
    tails = words(lines)
    lengths = [sum(len(w) == n for w in tails) for n in range(7)]
    assert len(tails) == 326 == len(over("abcde")) and lengths == [1, 0, 15, 20, 75, 114, 101]
    assert not faults(tails, LETTERS)
    print("326 tails; without any one letter each word over the other five comes out exactly once")

    low = [1, 2, *(len(over(LETTERS[:k - 1])) for k in range(2, 7))]
    print("orders for six fields:", total := sum(comb(6, r) * low[6 - r] for r in range(7)))
    assert total == 1099

    assert all(faults(tails[:i] + tails[i + 1:], LETTERS) for i in range(0, 326, 25))
    assert faults([*tails[:-1], tails[-2]], LETTERS) and faults([*tails[:-1], "febcdb"], LETTERS)

    copies = {"".join(s["abcde".index(x)] for x in w) for s in combinations(LETTERS, 5) for w in five()}
    assert len(copies) == 225 and all(w.replace("f", "") != "abdec" for w in copies)
    for w in ["abdec", *("abdec"[:i] + "f" + "abdec"[i:] for i in range(6))]:
        clash = [(m, v) for m in LETTERS for v in sorted(copies) if v != w and v.replace(m, "") == w.replace(m, "")]
        assert clash
        print(f"copies of the five-letter tails with {w}: the same as {clash[0][1]} without {clash[0][0]}")


if __name__ == "__main__":
    main()
