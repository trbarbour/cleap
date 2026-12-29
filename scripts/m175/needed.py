#!/usr/bin/env python3
"""Step M175: random requests whose contradiction needs one division, beside long guards, in the format of `scripts/m135/asked.py`.

    needed.py SEED COUNT        # COUNT of each kind to the standard output

Two guards say `m <= d * s <= m + g` for a sum `s` with coefficients up to 3, and no multiple of `d` lies there. So the guards contradict one another, and the division of one of them by `d` shows it.
Up to 3 other short guards and one or two long ones stand beside them. The long ones come first (`late`) or last (`early`). In `alone` they are over two unknowns of their own."""
import random
import sys

KINDS = ("late", "early", "alone")
BITS = (40, 60, 70, 90, 130, 200)
Row = tuple[list[int], int]


def request(r: random.Random, kind: str) -> tuple[int, list[Row]]:
    n = r.randint(2, 4)
    own = 2 if kind == "alone" else 0
    d = r.randint(2, 12)
    s = [0] * n
    while not any(s):
        s = [r.randint(-3, 3) for _ in range(n)]
    m = d * r.randint(-3, 3) + r.randint(1, d - 1)
    g = r.randint(0, d - 1 - m % d)
    pair = [([-d * c for c in s], m), ([d * c for c in s], -m - g)]
    r.shuffle(pair)
    others = [([r.randint(-9, 9) if r.random() < 0.8 else 0 for _ in range(n)], r.randint(-30, 0)) for _ in range(r.randint(0, 3))]
    long = []
    for _ in range(r.randint(1, 2)):
        bits = r.choice(BITS)
        cs = [r.choice((-1, 1)) * r.getrandbits(bits) for _ in range(own or n)]
        long.append(([0] * n + cs if own else cs, -r.getrandbits(bits)))
    short = [(cs + [0] * own, k) for cs, k in others + pair]
    return n + own, [row for row in (short + long if kind == "early" else long + short) if any(row[0])]


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    seed, count = map(int, sys.argv[1:])
    for kind in KINDS:
        r = random.Random(f"{kind}{seed}")
        for i in range(count):
            n, rows = request(r, kind)
            print(f"{kind}:{i}\t{n}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}")


if __name__ == "__main__":
    main()
