"""Step REP83: the table of Cleap/Tests/REP83Six.lean, checked from the definitions, with no solver and none of the Lean checks.

Each list over five fields comes once from the 328 tails when the sixth field is erased, and what is over is the note's pair.
"""
import re
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

ALL = "123456"
PAIRS = {"1": ("23465", "24356"), "2": ("13465", "14356"), "3": ("12465", "21456"),
         "4": ("12365", "21356"), "5": ("12436", "21346"), "6": ("12435", "21345")}


def lists(fields: str) -> list[str]:
    return ["".join(p) for n in range(len(fields) + 1) for p in permutations(fields, n)]


source = (Path(__file__).resolve().parents[2] / "Cleap/Tests/REP83Six.lean").read_text()
table = ["" if n == "0" else n for n in re.findall(r"\d+", re.search(r"def numbers[^\[]*\[([^\]]*)\]", source)[1])]
assert len(table) == len(set(table)) == 328 and "" in table and set(table) <= set(lists(ALL))

for m in ALL:
    got = Counter(w.replace(m, "") for w in table)
    got.subtract(lists(ALL.replace(m, "")))
    assert +got == Counter(PAIRS[m]) and min(got.values()) == 0, m
print("328 different tails; for each field the surplus is the pair of the note")

for i, j in combinations(ALL, 2):
    assert sorted(w.replace(j, "") for w in PAIRS[i]) == sorted(w.replace(i, "") for w in PAIRS[j])
print("all 15 overlaps agree")

fit = {w: sum(w.replace(m, "") in PAIRS[m] for m in ALL) for w in lists(ALL)}
assert max(fit.values()) < 6
print(f"of {len(fit)} lists none fits all six pairs; the best fits {max(fit.values())}")

for w in table:
    rest = [v for v in table if v != w]
    assert any(w.replace(m, "") not in {v.replace(m, "") for v in rest} for m in ALL)
print("each tail is needed")
print("tails by length:", [sum(len(w) == n for w in table) for n in range(7)])
