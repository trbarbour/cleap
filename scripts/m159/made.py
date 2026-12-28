#!/usr/bin/env python3
"""Step M159: the long requests and the made ones, as lines for Runs.lean.

    made.py first|held|again OUT

The bakeries and the exams are step M121's, each with a derivation that has no line to spare: for a bakery one division a day and the sum, for the exams the one that `apps.py` writes.

The others are made. Every guard says that a sum with coefficients of at least 0 is below zero. The first line takes guard 0, and each other line adds one more guard, so the last line is a contradiction. `first`, `held` and `again` have other seeds and other sizes.

* `dense-N-S`: S of 100 numbers in each guard aren't zero, over N unknowns.
* `fill-N-L`: each guard has its own N / L unknowns, so line i is full in the first i / L of its places."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "../m121"))
import apps  # noqa: E402

Row = tuple[list[int], int]


def dense(rng: random.Random, n: int, share: int, lines: int) -> list[Row]:
    count = max(1, n * share // 100)
    rows = []
    for _ in range(lines + 1):
        at = set(rng.sample(range(n), count))
        rows.append(([rng.randint(1, 9) if j in at else 0 for j in range(n)], rng.randint(1, 3)))
    return rows


def fill(rng: random.Random, n: int, lines: int) -> list[Row]:
    each = n // (lines + 1)
    return [([rng.randint(1, 9) if i * each <= j < (i + 1) * each else 0 for j in range(n)], rng.randint(1, 3)) for i in range(lines + 1)]


def request(name: str, rows: list[Row]) -> str:
    (cs, k), before = rows[0], "r0"
    said = []
    for i, (ds, m) in enumerate(rows[1:]):
        cs, k = [c + d for c, d in zip(cs, ds, strict=True)], k + m
        said.append(f"1{before}+1r{i + 1}={','.join(map(str, cs))}:{k}")
        before = f"l{i}"
    asked = ";".join(f"{','.join(map(str, c))}:{b}" for c, b in rows)
    return "\t".join([name, str(len(cs)), asked, ";".join([*said, f"!{before}"])])


def text(name: str, rows: list[Row], proof: str) -> str:
    return "\t".join([name, str(len(rows[0][0])), ";".join(map(apps.text, rows)), proof])


def bakery(days: int, size: int, seed: int) -> str:
    rows = apps.batches(days, size, seed)
    whole = [-(-k // size) for _, k in rows[:-1]]
    lines = [f"/{size}r{i}=" + apps.text(apps.row(days, {i: -1}, w)) for i, w in enumerate(whole)]
    total = "+".join([f"1r{days}", *(f"1l{i}" for i in range(days))])
    lines.append(f"{total}=" + apps.text(apps.row(days, {}, sum(whole) + rows[-1][1])))
    return text(f"bakery-{days}", rows, ";".join([*lines, f"!l{days}"]))


def exams(slots: int) -> str:
    return text(f"exams-{slots + 1}", apps.exams(slots), apps.exams_proof(slots))


BAKERIES = {"first": [(10, 12, 1), (28, 12, 1), (56, 12, 1), (84, 20, 5)], "held": [(14, 12, 21), (45, 20, 22), (70, 12, 6), (91, 24, 7)],
            "again": [(20, 12, 31), (50, 20, 32), (63, 12, 33), (77, 24, 34)]}
SLOTS = {"first": [4, 6], "held": [5, 7], "again": [3, 8]}
WIDTHS = {"first": (8, 16, 32, 64), "held": (6, 12, 24, 48, 80), "again": (10, 20, 40, 72)}
SHARES = {"first": (5, 25, 50, 100), "held": (10, 35, 70, 100), "again": (4, 15, 45, 90)}
FILLS = {"first": [(16, 15), (32, 15), (64, 15), (64, 31)], "held": [(20, 19), (48, 15), (80, 19)], "again": [(24, 23), (40, 19), (72, 17)]}


def main() -> None:
    which = sys.argv[1]
    rng = random.Random(which)
    out = [bakery(*b) for b in BAKERIES[which]] + [exams(s) for s in SLOTS[which]]
    out += [request(f"dense-{n}-{share}", dense(rng, n, share, 20)) for n in WIDTHS[which] for share in SHARES[which]]
    out += [request(f"fill-{n}-{lines}", fill(rng, n, lines)) for n, lines in FILLS[which]]
    Path(sys.argv[2]).write_text("".join(line + "\n" for line in out), encoding="utf-8")


if __name__ == "__main__":
    main()
