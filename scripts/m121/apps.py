#!/usr/bin/env python3
"""Step M121: the two applications, as requests and, for the exams, with a derivation written out.

    apps.py DIR

`batches`: a bakery sells what it bakes on the same day, in whole batches. The demand of each day is known. The oven has time for so many batches in all, which is one too few.
`exams`: some exams each clash with every other one, so no two may share a slot. There is one slot too few. A user writes one guard for each clash and slot.

A row is `coefficients:constant` and says that the sum is at most 0, as in `scripts/m46/cases.py`."""

import random
import sys
from itertools import combinations
from pathlib import Path

Row = tuple[list[int], int]


def row(n: int, entries: dict[int, int], k: int) -> Row:
    return [entries.get(i, 0) for i in range(n)], k


def text(r: Row) -> str:
    return f"{','.join(map(str, r[0]))}:{r[1]}"


def batches(days: int, size: int, seed: int) -> list[Row]:
    draw = random.Random(seed)
    demand = [draw.randint(2 * size, 6 * size) for _ in range(days)]
    whole = sum(-(-d // size) for d in demand)
    return [row(days, {i: -size}, d) for i, d in enumerate(demand)] + [row(days, dict.fromkeys(range(days), 1), 1 - whole)]


def exams(slots: int) -> list[Row]:
    """Unknown `e * slots + t` is 1 where the exam `e` is in the slot `t`."""
    many = slots + 1
    n = many * slots
    rows = [row(n, {e * slots + t: -1 for t in range(slots)}, 1) for e in range(many)]
    return rows + [row(n, {a * slots + t: 1, b * slots + t: 1}, -1) for t in range(slots) for a, b in combinations(range(many), 2)]


def exams_proof(slots: int) -> str:
    """For each slot: among the first three exams at most one, then among four, and so on. At the end every exam has a slot, and the slots are too few."""
    many = slots + 1
    n = many * slots
    pairs = list(combinations(range(many), 2))
    lines: list[str] = []
    ends: list[str] = []
    for t in range(slots):

        def clash(a: int, b: int, t: int = t) -> str:
            return f"r{many + t * len(pairs) + pairs.index((a, b))}"

        before = clash(0, 1)
        for e in range(2, many):
            within = range(e + 1)
            lines.append("+".join([f"{e - 1}{before}", *(f"1{clash(a, e)}" for a in range(e))]) + "=" + text(row(n, {a * slots + t: e for a in within}, 1 - 2 * e)))
            lines.append(f"/{e}l{len(lines) - 1}=" + text(row(n, {a * slots + t: 1 for a in within}, -1)))
            before = f"l{len(lines) - 1}"
        ends.append(f"1{before}")
    lines.append("+".join([f"1r{e}" for e in range(many)] + ends) + "=" + text(row(n, {}, 1)))
    return ";".join(lines) + f";!l{len(lines) - 1}"


# Days, pieces in a batch, seed. The last two, and the exams with 8 and 9 slots, were first run for the counted run.
BATCHES = [(5, 12, 1), (10, 12, 1), (28, 12, 1), (56, 12, 1), (28, 8, 2), (56, 8, 2), (56, 20, 3), (84, 12, 4), (84, 20, 5), (70, 12, 6), (91, 24, 7)]
SLOTS = [2, 3, 4, 5, 6, 7, 8, 9]


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    asked: list[tuple[str, list[Row], str]] = [(f"batches-{d}-{s}-{seed}", batches(d, s, seed), "") for d, s, seed in BATCHES]
    asked += [(f"exams-{s + 1}-{s}", exams(s), exams_proof(s)) for s in SLOTS]
    (out / "apps.in").write_text("".join(f"{name}\tany\t{len(rows[0][0])}\t{';'.join(map(text, rows))}\n" for name, rows, _ in asked))
    (out / "written.tsv").write_text("".join(f"{name}\t{proof}\n" for name, _, proof in asked if proof))
    print(f"{len(asked)} requests")


if __name__ == "__main__":
    main()
