#!/usr/bin/env python3
"""Step M39: the draw and the challenge. PROTOCOL.md has the reasons, and was fixed before anything ran.

    rows.py DIR    the challenge's files DIR/<family>-sum.in and DIR/<family>-near.in, and DIR/draw.tsv; DIR has the files of scripts/m33/cases.py

  many     3 to 5 unknowns and 40 to 70 guards, of which three contradict each other: near M30's limit of 60 facts
  loop     15 to 30 unknowns, each at least a step above the one before, in a circle, and as many loose guards: many simplex steps, easy eliminations
  planted  8 to 12 unknowns and 14 to 24 guards; the last one contradicts a sum of the others
  large    3 to 5 unknowns with coefficients up to 3,000: many divisors for M30's rounding

  big         added after the first runs: `2c * a = 2c * b + c` for c from 1,000 to 1,000,000, which has no solution

Each other family has 200 systems, and each system asks for any result. `-near` moves the constants just as far as a drawn point needs."""
import random
import sys
from collections.abc import Callable
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m33"))
from cases import Guard, Request  # noqa: E402

COUNT = 200
Rows = list[Guard]


def row(coeffs: list[int], const: int) -> Guard:
    return Guard(coeffs, False, const)


def against(rnd: random.Random, some: Rows, spread: int) -> Guard:
    """A guard that contradicts a sum of `some`: with multipliers m, `sum m * row + this` has no unknown and a constant of 1 or more."""
    m = [rnd.randint(1, spread) for _ in some]
    n = len(some[0].coeffs)
    total = [sum(k * g.coeffs[j] for k, g in zip(m, some, strict=True)) for j in range(n)]
    return row([-c for c in total], rnd.randint(1, 3) - sum(k * g.const for k, g in zip(m, some, strict=True)))


def loose(rnd: random.Random, n: int, size: int) -> Guard:
    return row([rnd.randint(-size, size) for _ in range(n)], -rnd.randint(5, 40))


def many(rnd: random.Random) -> tuple[int, Rows]:
    n = rnd.randint(3, 5)
    two = [loose(rnd, n, 4) for _ in range(2)]
    return n, two + [against(rnd, two, 3)] + [loose(rnd, n, 4) for _ in range(rnd.randint(37, 67))]


def loop(rnd: random.Random) -> tuple[int, Rows]:
    n = rnd.randint(15, 30)
    order = rnd.sample(range(n), n)

    def step(a: int, b: int, k: int) -> Guard:
        return row([int(j == a) - int(j == b) for j in range(n)], k)

    ring = [step(a, b, rnd.randint(0, 2)) for a, b in zip(order, order[1:] + order[:1], strict=True)]
    ring[0] = ring[0]._replace(const=ring[0].const + 1)
    return n, ring + [step(a, b, -rnd.randint(5, 40)) for a, b in (rnd.sample(range(n), 2) for _ in range(n))]


def planted(rnd: random.Random) -> tuple[int, Rows]:
    n = rnd.randint(8, 12)
    some = [row([rnd.randint(-4, 4) for _ in range(n)], rnd.randint(-15, 15)) for _ in range(rnd.randint(13, 23))]
    return n, some + [against(rnd, rnd.sample(some, rnd.randint(4, 8)), 4)]


def large(rnd: random.Random) -> tuple[int, Rows]:
    n = rnd.randint(3, 5)
    some = [row([rnd.randint(-1000, 1000) for _ in range(n)], rnd.randint(-5000, 5000)) for _ in range(rnd.randint(3, 6))]
    return n, some + [against(rnd, some[:2], 2)]


FAMILIES: dict[str, tuple[int, Callable[[random.Random], tuple[int, Rows]]]] = {"many": (3911, many), "loop": (3912, loop), "planted": (3913, planted), "large": (3914, large)}


def challenge() -> dict[str, list[Request]]:
    files: dict[str, list[Request]] = {}
    for name, (seed, make) in FAMILIES.items():
        rnd = random.Random(seed)
        sums, near = files.setdefault(f"{name}-sum", []), files.setdefault(f"{name}-near", [])
        for i in range(COUNT):
            n, gs = make(rnd)
            rnd.shuffle(gs)
            y = [rnd.randint(0, 6) for _ in range(n)]
            sums.append(Request(f"{name}:{i}", None, n, gs))
            near.append(Request(f"{name}:{i}-near", None, n, [g.moved(y) for g in gs]))
    return files


def draw(out: Path) -> list[tuple[str, str]]:
    known = {tuple(line.split("\t")[:2]) for line in (HERE.parent / "m33" / "cold-table.tsv").open()}
    rnd = random.Random(3901)
    drawn = []
    for name in ("narrow", "wide", "equalities"):
        keys = [f"{a}() {b}" for a, b, *_ in (line.split("\t") for line in (out / f"{name}.in").open())]
        drawn += [(name, k) for k in rnd.sample([k for k in keys if (name, k) not in known], 60)]
    return drawn


def main() -> None:
    out = Path(sys.argv[1])
    for name, requests in challenge().items():
        (out / f"{name}.in").write_text("".join(r.line() for r in requests))
    big = [Request(f"big:{c}", None, 2, [Guard([2 * c, -2 * c], True, c)]) for c in (1000, 10_000, 100_000, 1_000_000)]
    (out / "big.in").write_text("".join(r.line() for r in big))
    (out / "draw.tsv").write_text("".join(f"{s}\t{k}\n" for s, k in draw(out)))


if __name__ == "__main__":
    main()
