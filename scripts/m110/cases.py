#!/usr/bin/env python3
"""Step M110: the requests for `m110`, as PROTOCOL.md describes them.

    cases.py DIR SEED

A line is a name, the number of unknowns, and the guards as `coefficients:constant`, each at most 0."""
import random
import sys
from pathlib import Path

#        digits, unknowns, guards
SETS = {"short": (8, (3, 5), (4, 7)), "long": (32, (3, 5), (4, 7)), "wide": (8, (6, 8), (8, 12))}


def main() -> None:
    out, seed = Path(sys.argv[1]), int(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for i, (name, (digits, unknowns, guards)) in enumerate(SETS.items()):
        rnd = random.Random(10 * seed + i)
        most = 2 ** digits - 1
        with (out / f"{name}.in").open("w") as f:
            for j in range(1500):
                n, rows = rnd.randint(*unknowns), []
                for _ in range(rnd.randint(*guards)):
                    cs, k = [rnd.randint(-most, most) for _ in range(n)], rnd.randint(-8 * most, 8 * most)
                    rows.append((cs, k))
                    if rnd.randrange(4) == 0:
                        rows.append(([-c for c in cs], -k))
                f.write(f"{name}:{j}\t{n}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}\n")


if __name__ == "__main__":
    main()
