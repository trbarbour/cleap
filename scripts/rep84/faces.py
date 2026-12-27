#!/usr/bin/env python3
"""Step REP84: two tails too many, seen on fewer fields. A second reading that shares no code with Lean.

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP84.md. A tail is a string without repetitions. A table has
the surplus `rs` if, without any letter `m`, its tails are the strings over the other letters, once each, and those of
`rs` without `m` once more.

1. Every pair of tails for four letters is added to a tight table. On every set of letters, the empty one included, the
   tails over it have the surplus that lies over it.
2. In these tables, and in a table that has neither of its two extra strings, each tail is left out once. The demands
   are still met exactly if for each letter an extra string is the same without it.
3. For five letters and any two strings, only these two can be left out. For four there are others.

    python3 scripts/rep84/faces.py     about a second
"""
from __future__ import annotations

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from typing import Final, List, Sequence

TIGHT: Final[List[str]] = ["", "bd", "bc", "ad", "ab", "ac", "cd", "dba", "cba", "dca", "dcb"]
ABSENT: Final[List[str]] = ["", "ba", "bc", "ca", "da", "db", "dc", "acb", "adb", "bda", "cad", "cbd", "dac",
                            "abcd", "badc", "cdba", "dbca", "dcab"]


def words(letters: str) -> List[str]:
    return ["".join(t) for n in range(len(letters) + 1) for t in permutations(letters, n)]


def surplus(table: Sequence[str], letters: str, rs: Sequence[str]) -> bool:
    return all(Counter(w.replace(m, "") for w in table) ==
               Counter(words(letters.replace(m, ""))) + Counter(r.replace(m, "") for r in rs) for m in letters)


def meets(table: Sequence[str], letters: str) -> bool:
    return all({w.replace(m, "") for w in table} >= set(words(letters.replace(m, ""))) for m in letters)


def over(table: Sequence[str], letters: str) -> List[str]:
    return [w for w in table if set(w) <= set(letters)]


def tight_four() -> List[str]:
    """A tight table that has these eleven tails, by trying tails with all letters."""
    full = ["".join(t) for t in permutations("abcd")]
    for more in combinations(full, 5):
        if surplus(TIGHT + list(more), "abcd", []):
            return TIGHT + list(more)
    raise AssertionError("no tight table")


def free(rs: Sequence[str], letters: str) -> List[str]:
    """The strings that are the same as one of `rs` without each letter, maybe another one each time."""
    return [w for w in words(letters) if all(any(r.replace(m, "") == w.replace(m, "") for r in rs) for m in letters)]


def main() -> None:
    letters = "abcd"
    base = tight_four()
    sets = ["".join(s) for n in range(5) for s in combinations(letters, n)]
    pairs = list(combinations_with_replacement(words(letters), 2))
    for p, q in pairs:
        table = base + [p, q]
        assert surplus(table, letters, [p, q])
        for s in sets:
            assert surplus(over(table, s), s, over([p, q], s)), (p, q, s)
    print(f"{len(pairs)} pairs added to a tight table, and {len(sets)} sets of letters each")

    def left_out(table: List[str], rs: List[str]) -> int:
        ok = set(free(rs, letters))
        for i, w in enumerate(table):
            assert meets(table[:i] + table[i + 1:], letters) == (w in ok), (w, rs)
        return len(ok & set(table))

    for p, q in pairs[::7]:
        left_out(base + [p, q], [p, q])
    extra = ["dba", "dca"]
    assert surplus(ABSENT, letters, extra) and not set(extra) & set(ABSENT) and left_out(ABSENT, extra) == 0
    print("a table without its two extra strings: no tail of it can be left out")

    more = [set(free([p, q], letters)) - {p, q} for p, q in pairs]
    assert any(more) and set(free(["abcd", "badc"], letters)) == {"abcd", "badc", "abdc", "bacd"}
    five = words("abcde")
    codes = {w: tuple(w.replace(m, "") for m in "abcde") for w in five}
    # A third string would share three of its five parts with one of the two, so three parts have to determine a string.
    for three in combinations(range(5), 3):
        assert len({tuple(c[i] for i in three) for c in codes.values()}) == len(five)
    print(f"four letters: {sum(map(bool, more))} pairs leave a third string free; five letters: none")


if __name__ == "__main__":
    main()
