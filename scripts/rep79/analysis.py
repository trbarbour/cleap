#!/usr/bin/env python3
"""Step REP79: how often the tails for seven fields serve each demand, and one exchange, checked without Lean.

    python3 scripts/rep79/analysis.py             the tables of the report
    python3 scripts/rep79/analysis.py --before    print the 2,001 tails of step REP63 for local.rs
    python3 scripts/rep79/analysis.py --after     print the 1,999 tails

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP79.md. The digits 1 to 7 are the fields. A demand is a field
and a tail without it. A tail serves it if it is the same once the field is taken out. This program shares no code with Lean
or local.rs. It reads the exchange from Cleap/Tests/REP79Best.lean.
"""
from __future__ import annotations

import re
import sys
from collections import Counter
from itertools import chain, combinations, permutations
from pathlib import Path
from typing import Final

TESTS: Final = Path(__file__).resolve().parents[2] / "Cleap" / "Tests"
FIELDS: Final = "1234567"
SMALLER: Final = 4439  # the orders after which fewer than seven fields are left (step REP63)

Demand = tuple[str, str]


def block(name: str, definition: str) -> str:
    source = (TESTS / name).read_text(encoding="utf-8")
    found = re.search(rf"^def {definition} : [^\n]*? := (\[.*?\])\n\n", source, re.S | re.M)
    assert found is not None, f"no {definition} in {name}"
    return found.group(1)


def before() -> list[str]:
    return ["", *chain.from_iterable(n.split("0") for n in re.findall(r"\d+", block("REP63Best.lean", "numbers")))]


def exchange() -> tuple[list[str], list[str]]:
    """The tails that go and those that come. In the module the fields are 0 to 6."""

    def words(definition: str) -> list[str]:
        rows = re.findall(r"\[([\d, ]+)\]", block("REP79Best.lean", definition))
        return ["".join(str(int(x) + 1) for x in row.split(",")) for row in rows]

    return words("old"), words("new")


def demands(tail: str) -> list[Demand]:
    return [(m, tail.replace(m, "")) for m in FIELDS]


def times(tails: list[str]) -> Counter[Demand]:
    return Counter(chain.from_iterable(map(demands, tails)))


def check(tails: list[str]) -> None:
    """Each demand is served, the empty tail is there, and no tail is there twice or has a field twice."""
    assert len(set(tails)) == len(tails) and "" in tails
    assert all(set(w) <= set(FIELDS) and len(set(w)) == len(w) for w in tails)
    wanted = {(m, "".join(u)) for m in FIELDS for n in range(7) for u in permutations(FIELDS.replace(m, ""), n)}
    assert set(times(tails)) == wanted


def refused(tails: list[str]) -> bool:
    try:
        check(tails)
    except AssertionError:
        return True
    return False


def table(tails: list[str]) -> None:
    served = times(tails)
    print(f"\n{len(tails)} tails, {len(tails) + SMALLER} orders, {len(served)} demands")
    lengths = Counter(map(len, tails))
    print("tails by length:", ", ".join(f"{n}: {lengths[n]}" for n in sorted(lengths)))
    print("demands by the number of tails that serve them:", dict(sorted(Counter(served.values()).items())))
    print("services left over, by the field taken out and the length of what is left:")
    for m in FIELDS:
        row = [sum(k - 1 for (x, u), k in served.items() if x == m and len(u) == n) for n in range(7)]
        print(f"  {m}: {sum(row):3} = {' + '.join(map(str, row))}")
    spare = Counter(sum(served[d] > 1 for d in demands(w)) for w in tails)
    print("tails by how many of their seven demands another serves too:", dict(sorted(spare.items())))
    support = Counter(frozenset(w) for w in tails)
    for n in range(2, 8):
        sizes = Counter(support[frozenset(s)] for s in combinations(FIELDS, n))
        print(f"  sets of {n} fields by the number of their tails:", dict(sorted(sizes.items())))


def main() -> None:
    first = before()
    old, new = exchange()
    assert set(old) <= set(first) and not set(new) & set(first)
    second = [w for w in first if w not in old] + new
    if sys.argv[1:] in (["--before"], ["--after"]):
        print(" ".join(w or "0" for w in (first if sys.argv[1] == "--before" else second)))
        return
    assert not sys.argv[1:], __doc__
    for tails in (first, second):
        check(tails)
        table(tails)
    print(f"\n{' '.join(old)} -> {' '.join(new)}")
    after = times(second)
    for w in old:
        for m, u in demands(w):
            others = [v for v in second if (m, u) in demands(v)]
            assert len(others) == after[m, u] >= 1
            print(f"  {w} without {m} = {u}: {' '.join(others)}")
    for wrong in ([w for w in second if w != "3762154"], [w for w in second if w not in new] + ["7362547"], [*second, "11"]):
        assert refused(wrong)


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    main()
