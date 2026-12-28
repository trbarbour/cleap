#!/usr/bin/env python3
"""Step M155: random requests with short and long guards together, in the format of `scripts/m135/asked.py`.

    mixed.py SEED COUNT        # COUNT of each kind to the standard output

2 to 7 short guards (coefficients up to 9, constants up to 30), and one or two long ones of 40 to 200 bits, over 2 to 5 unknowns. The long ones come first (`front`), last (`back`), or anywhere (`mixed`)."""
import random
import sys

KINDS = ("front", "mixed", "back")
BITS = (40, 60, 70, 90, 130, 200)
Row = tuple[list[int], int]


def short(r: random.Random, n: int) -> Row:
    return [r.randint(-9, 9) if r.random() < 0.8 else 0 for _ in range(n)], r.randint(-30, 30)


def long(r: random.Random, n: int, bits: int) -> Row:
    return [r.choice((-1, 1)) * r.getrandbits(bits) if r.random() < 0.8 else 0 for _ in range(n)], r.choice((-1, 1)) * r.getrandbits(bits + r.randint(0, 4))


def request(r: random.Random, kind: str) -> tuple[int, list[Row]]:
    n = r.randint(2, 5)
    rows = [short(r, n) for _ in range(r.randint(2, 7))] + [long(r, n, r.choice(BITS)) for _ in range(r.randint(1, 2))]
    if kind == "front":
        rows.reverse()
    elif kind == "mixed":
        r.shuffle(rows)
    return n, [row for row in rows if any(row[0])]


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
