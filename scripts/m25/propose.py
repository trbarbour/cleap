#!/usr/bin/env python3
"""Step M25 (doc/TASK-LEAN-PARALLEL-501.md): certificates for the requests that step M17 left open, from exact arithmetic.

  scripts/m25/propose.py [--check]    writes scripts/m25/certificates.tsv, or compares it

Nothing here is trusted: Lean checks each line on the original term (`Replay.lean`). The systems are drawn again from the seeds of
scripts/m15/Measure.lean, and Lean draws them for itself. A line is a request and
  box        for each unknown, one multiplier for each row: the least upper bound that a sum of rows gives,
             and last a denominator d and a solution z/d of the rows in fractions;
  unbounded  an unknown i, a denominator d, a solution z/d of the rows in fractions, and a direction r in which i grows for ever.
By duality one of the two always exists where the rows have a solution in fractions.
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
RECIPES = {"A": (7, -3, 2, 9, 20000), "B": (11, -1, 1, 9, 20000), "C": (13, -2, 2, 120, 10000)}


def draw(seed, lo, hi, k, count):
    """Lean's `mkStdGen` and `randNat`, as the recipes use them."""
    a, b = seed + 1, 1

    def number(low, high):
        nonlocal a, b
        a, b = 40014 * a % 2147483563, 40692 * b % 2147483399
        return low + (a - b + (2147483562 if a <= b else 0) - 1) % (high - low + 1)

    out = []
    for _ in range(count):
        n, m = number(2, 4), number(1, 5)
        rows = [([number(lo, hi) for _ in range(n)][::-1], number(-k, k)) for _ in range(m)]
        out.append((n, rows[::-1]))
    return out


def solve(columns, b):
    """The solution of a square linear system, or None."""
    n = len(b)
    m = [[Fraction(c[i]) for c in columns] + [Fraction(b[i])] for i in range(n)]
    for j in range(n):
        p = next((r for r in range(j, n) if m[r][j]), None)
        if p is None:
            return None
        m[j], m[p] = m[p], m[j]
        m[j] = [x / m[j][j] for x in m[j]]
        for r in range(n):
            if r != j and m[r][j]:
                m[r] = [x - m[r][j] * y for x, y in zip(m[r], m[j])]
    return [r[-1] for r in m]


def basic(columns, b):
    """The solutions x >= 0 of `columns x = b` with as few numbers as equations, each filled up with zeros."""
    for chosen in combinations(range(len(columns)), len(b)):
        x = solve([columns[c] for c in chosen], b)
        if x is not None and min(x) >= 0:
            full = [Fraction(0)] * len(columns)
            for c, y in zip(chosen, x):
                full[c] = y
            yield full


def unit(n, i, c=1):
    return [c if j == i else 0 for j in range(n)]


def whole(xs):
    d = lcm(*(x.denominator for x in xs))
    return [int(x * d) for x in xs], d


def multipliers(n, rows, i):
    """The sum of rows with the least bound on the unknown i: its coefficients are at least those of the unknown alone."""
    columns = [cs for cs, _ in rows] + [unit(n, j, -1) for j in range(n)]
    sums = [x[: len(rows)] for x in basic(columns, unit(n, i))]
    return whole(min(sums, key=lambda ls: -sum(l * k for l, (_, k) in zip(ls, rows))))[0] if sums else None


def fraction(n, rows):
    m = len(rows)
    columns = [[cs[i] for cs, _ in rows] for i in range(n)] + [unit(m, t) for t in range(m)]
    return next((x[:n] for x in basic(columns, [-k for _, k in rows])), None)


def direction(n, rows, i):
    m = len(rows)
    columns = [[cs[j] for cs, _ in rows] + [int(j == i)] for j in range(n)] + [unit(m + 1, t) for t in range(m)]
    return next((x[:n] for x in basic(columns, [0] * m + [1])), None)


def lines():
    systems = {s: draw(*r) for s, r in RECIPES.items()}
    for line in (HERE / "../m17/outcomes.tsv").read_text().splitlines():
        name, value, verdict, _ = line.split("\t")
        if verdict != "open" or value == "any":
            continue
        n, guards = systems[name[0]][int(name[2:])]
        rows = guards + [(unit(n, 0), -int(value)), (unit(n, 0, -1), int(value))]
        z, d = whole(fraction(n, rows))
        lss = [multipliers(n, rows, i) for i in range(n)]
        if None in lss:
            i = lss.index(None)
            yield f"{name}\t{value}\tunbounded\t{[[i, d], z, whole(direction(n, rows, i))[0]]}"
        else:
            yield f"{name}\t{value}\tbox\t{lss + [[d], z]}"


if __name__ == "__main__":
    text = "\n".join(lines()) + "\n"
    target = HERE / "certificates.tsv"
    if sys.argv[1:] == ["--check"]:
        if target.read_text() != text:
            sys.exit("certificates.tsv differs")
        print("the same as certificates.tsv")
    else:
        target.write_text(text)
