#!/usr/bin/env python3
"""Step M84: the requests, in the form of `scripts/m30/cases.py`.

    cases.py DIR

  old   the nine files of steps M30 and M34 in one, each name with its file in front (DIR must have them already)
  deep  2,000 systems whose guards share out something between two unknowns again and again, so that trees have many nodes (seed 84)
  held  3,000 new systems with 3 to 6 unknowns and 4 to 9 guards (seed 85), fixed before the first full run"""
import importlib.util
import random
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

FILES = ["known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider"]
HELD = m34.Shape("X", 85, 3000, (3, 6), (4, 9), 6, 25)


def deep(rng: random.Random, name: str) -> str:
    """Two or three pairs with `s <= x + y`, a limit for each unknown, and a limit for the sum of some of them that is often one too small."""
    pairs = rng.randint(2, 3)
    n = 2 * pairs
    rows: list[tuple[list[int], int]] = []
    needs = [rng.randint(2, 6) for _ in range(pairs)]
    for p, s in enumerate(needs):
        rows.append(([-1 if j // 2 == p else 0 for j in range(n)], s))
    for j in range(n):
        if rng.random() < 0.6:
            rows.append(([int(i == j) for i in range(n)], -rng.randint(1, needs[j // 2])))
    for weights in range(rng.randint(1, 2)):
        rows.append(([rng.randint(1, 2 + weights) for _ in range(n)], -(sum(needs) + rng.randint(-1, 2))))
    rng.shuffle(rows)
    return "\t".join([name, "any", str(n), ";".join(",".join(map(str, cs)) + f":{k}" for cs, k in rows)]) + "\n"


def main() -> None:
    out = Path(sys.argv[1])
    old: list[str] = []
    for name in FILES:
        for line in (out / f"{name}.in").open():
            fields = line.rstrip("\n").split("\t")
            assert len(fields) == 4, line
            # A few old requests ask for one value. Here all of them ask for any.
            old.append("\t".join([f"{name}/{fields[0]}/{fields[1]}", "any", *fields[2:]]) + "\n")
    rng = random.Random(84)
    held: list[str] = [r.line() for r in m34.draw(HELD)]
    for name, lines in {"old": old, "deep": [deep(rng, f"D:{i}") for i in range(2000)], "held": held}.items():
        assert len({t.split("\t")[0] for t in lines}) == len(lines), "a name twice"
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
