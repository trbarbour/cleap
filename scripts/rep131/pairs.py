#!/usr/bin/env python3
"""Step REP131: the pairs of absent lists with six and four fields, again and without Lean.

    python3 scripts/rep131/pairs.py       # a second

It reads the lists of six fields that the report of step REP121 prints, and makes the pairs from the definitions. Then it
compares its pairs with those of step REP121's count, and the lists with those in Cleap/Tests/REP131Pairs.lean. That the
printed lists are all is no part of this.
"""
import re
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).parent.parent.parent
Word = tuple[int, ...]
RUNS = [{0, 1, 2}, {1, 2, 3, 4}, {2, 3, 4, 5}, {4, 5, 6}]  # step REP119: the common fields lie in one of these


def word(s: str) -> Word:
    return tuple(map(int, s))


def close(z: int, w: Word) -> Word:
    """The names in the part without z."""
    return tuple(x - (x > z) for x in w)


def back(w: Word) -> Word:
    return tuple(6 - x for x in reversed(w))


def printed(fields: int) -> set[Word]:
    """A row of the table in section 3 of step REP121's report."""
    row = next(l for l in (ROOT / "doc/reports/REPORT-REP121.md").read_text().splitlines() if l.startswith(f"| {fields} | "))
    return {word(s) for s in re.findall(rf"`(\d{{{fields}}})`", row)}


def main() -> None:
    four, six = printed(4), printed(6)
    assert (len(four), len(six)) == (3, 21)
    text = (ROOT / "Cleap/Tests/REP131Pairs.lean").read_text()
    lean = text[text.index("def six"):text.index("/-- The lists of six fields without")]
    assert {word(s.replace(", ", "")) for s in re.findall(r"\[(\d(?:, \d)+)\]", lean)} == six
    pairs = set()
    for z in range(7):
        for p in permutations([x for x in range(7) if x != z]):
            if close(z, p) not in six:
                continue
            for rest in combinations([x for x in range(7) if x != z], 3):
                for q in permutations((z, *rest)):
                    if all(close(a, q) in four for a in p if a not in q):
                        pairs.add((p, q))
    assert {(back(p), back(q)) for p, q in pairs} == pairs
    runs = {(p, q) for p, q in pairs if any(set(p) & set(q) <= r for r in RUNS)}
    print(f"{len(pairs)} pairs, {len(pairs) // 2} up to the mirror image; with step REP119 {len(runs) // 2}")
    assert (len(pairs), len(runs)) == (336, 252)


if __name__ == "__main__":
    main()
