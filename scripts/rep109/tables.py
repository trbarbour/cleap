#!/usr/bin/env python3
"""Step REP109: two tables for five fields with two tails too many, and which types of two extra lists are left for seven fields.
Without Lean.

A table has the surplus p, q if, without any field m, each list over the other fields is there once, and p and q without m
once more. The tables are counted here. A SAT solver found them (the planning round's program, not part of this step).
"""
from collections import Counter
from itertools import permutations, product

FIELDS = "01234"
WORDS = ["".join(p) for k in range(6) for p in permutations(FIELDS, k)]

# Three fields and four, two of them common: impossible for seven fields. Four fields each, all common.
TABLES = {
    ("012", "0134"):
        "- 01 02 03 04 12 13 14 24 32 34 102 201 230 231 310 410 420 421 423 430 431 0123 0142 0143 0234 0241 0314 "
        "0321 0432 1034 1204 1234 1320 1340 2103 2140 2143 2403 3012 3041 3142 3204 3241 3402 4012 4013 4132 01324 "
        "03412 04213 10243 13042 14032 14230 20134 20431 23104 23401 24130 30214 31240 34210 40231 41203 43102 "
        "43201",
    ("0123", "1032"):
        "- 01 02 03 04 12 13 14 32 42 43 210 230 231 234 240 241 310 340 341 410 0132 0213 0214 0243 0312 0314 0342 "
        "0412 0413 1023 1203 1204 1243 1302 1304 1342 1402 1403 3201 3204 3214 4201 4203 4213 4301 4302 4312 01234 "
        "01423 04321 10324 14320 20341 21043 21340 23014 24013 24310 30241 31042 31240 34012 34210 40231 41032 "
        "41230",
}


def check(p: str, q: str, table: list[str]) -> None:
    assert len(table) == len(set(table)) == 67 and "" in table and p not in table and q not in table
    for m in FIELDS:
        want = Counter(w for w in WORDS if m not in w) + Counter([p.replace(m, ""), q.replace(m, "")])
        assert Counter(w.replace(m, "") for w in table) == want
    print(f"surplus {p}, {q}: 67 tails, both lists absent")


def types() -> list[tuple[int, int, int]]:
    """The numbers of fields of p and q, the longer one first, and of common fields, that seven fields leave open."""
    return [(k, l, c) for k, l, c in product(range(3, 8), range(3, 8), range(8)) if c <= l <= k and k + l <= 7 + c
            and (k == c == 3 if l == 3 else c <= 4)]


if __name__ == "__main__":
    for (p, q), text in TABLES.items():
        check(p, q, ["" if w == "-" else w for w in text.split()])
    print("left for seven fields:", *types())
