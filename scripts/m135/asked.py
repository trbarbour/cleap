#!/usr/bin/env python3
"""Step M135: the requests, as PROTOCOL.md describes them.

    asked.py DIR SEED COUNT

writes COUNT requests of each random kind and the two families, in the format of `scripts/m106/cases.py`. A guard is `coefficients:constant`, at most 0."""
import random
import sys
from collections.abc import Callable
from pathlib import Path

Row = tuple[list[int], int]
Request = tuple[int, list[Row]]


def line(name: str, request: Request) -> str:
    n, rows = request
    return f"{name}\t{n}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}\n"


def equation(cs: list[int], k: int) -> list[Row]:
    return [(cs, k), ([-c for c in cs], -k)]


def twos(c: int) -> Request:
    """`2c·a = 2c·b + c`, step M39's family. It has no solution."""
    return 2, equation([2 * c, -2 * c], c)


def strip(d: int) -> Request:
    """`1 ≤ d (t - a - b) ≤ d - 1`, step M106's family. It has no solution, and only the divisor `d` shows it."""
    return 3, [([-d, d, d], 1), ([d, -d, -d], 1 - d)]


def close(rows: list[Row], point: list[int]) -> list[Row]:
    """Constants that let the point through, with a little room."""
    return [(cs, k - sum(c * x for c, x in zip(cs, point, strict=True))) for cs, k in rows]


def purse(rnd: random.Random) -> Request:
    """One equation `Σ cᵢ·xᵢ = b` with positive coefficients up to 2000, and a random `b`: a sum of coins."""
    n = rnd.randint(4, 12)
    cs = [rnd.randint(100, 2000) for _ in range(n)]
    return n, equation(cs, -rnd.randint(2000, 12000))


def crowd(rnd: random.Random) -> Request:
    """20 to 50 guards with small coefficients for 4 to 8 unknowns. Half have a planted point."""
    n = rnd.randint(4, 8)
    rows: list[Row] = [([rnd.randint(-9, 9) for _ in range(n)], -rnd.randint(0, 6)) for _ in range(rnd.randint(20, 50))]
    return n, close(rows, [rnd.randint(0, 9) for _ in range(n)]) if rnd.random() < 0.5 else [(cs, k + 9) for cs, k in rows]


def circle(rnd: random.Random) -> Request:
    """`xᵢ₊₁ ≥ xᵢ + kᵢ` around a circle of 15 to 30 unknowns, with equations between some."""
    n = rnd.randint(15, 30)
    ks = [rnd.randint(-3, 3) for _ in range(n)]
    rows: list[Row] = []
    for i, k in enumerate(ks):
        cs = [0] * n
        cs[i], cs[(i + 1) % n] = 1, -1
        rows += equation(cs, k) if rnd.random() < 0.3 else [(cs, k)]
    return n, rows


def thick(rnd: random.Random) -> Request:
    """6 to 12 unknowns, 8 to 20 guards, coefficients up to 1000."""
    n = rnd.randint(6, 12)
    rows: list[Row] = [([rnd.randint(-1000, 1000) for _ in range(n)], rnd.randint(-900, 900)) for _ in range(rnd.randint(8, 20))]
    return n, close(rows, [rnd.randint(0, 20) for _ in range(n)]) if rnd.random() < 0.5 else rows


def digits(rnd: random.Random) -> Request:
    """2 to 5 unknowns and 3 to 8 guards with numbers of up to 160 digits, the same length throughout a request."""
    n, size = rnd.randint(2, 5), rnd.randint(1, 160)
    most = 10 ** size
    rows: list[Row] = [([rnd.randint(-most, most) for _ in range(n)], rnd.randint(-most, most)) for _ in range(rnd.randint(3, 8))]
    return n, rows


KINDS: dict[str, Callable[[random.Random], Request]] = {"purse": purse, "crowd": crowd, "circle": circle, "thick": thick, "digits": digits}
POWERS = (*range(0, 21), 30, 36, 37, 38, 39, 40, 60, 75, 76, 77, 78, 79, 100, 150, 153, 154, 155, 200, 307, 308, 309, 400)
STRIPS = (2, 3, 5, 7, 11, 31, 97, 211, 307, 401, 499, 601, 701, 809, 907, 953, 997, 1009, 1511, 2003, 5003, 10007, 1000003, 10 ** 9 + 7)


def main() -> None:
    out, seed, count = Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    for i, (name, make) in enumerate(KINDS.items()):
        rnd = random.Random(1000 * seed + i)
        (out / f"{name}.in").write_text("".join(line(f"{name}:{j}", make(rnd)) for j in range(count)))
    (out / "twos.in").write_text("".join(line(f"twos:10^{k}{'+1' if one else ''}", twos(10 ** k + one)) for k in POWERS for one in (0, 1)))
    (out / "strip.in").write_text("".join(line(f"strip:{d}", strip(d)) for d in STRIPS))


if __name__ == "__main__":
    main()
