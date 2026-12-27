#!/usr/bin/env python3
"""Step M109: the requests for `m109`, as PROTOCOL.md describes them: step M70's sets and one with mixed coefficients.

    cases.py DIR"""
import random
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = 2000


def row(rng: random.Random, n: int) -> str:
    while True:
        cs = [0] * n
        for i in rng.sample(range(n), rng.randint(1, 3)):
            cs[i] = rng.choice((-3, -2, -1, 1, 2, 3))
        k = rng.randint(-6, 6)
        if k <= 0 or min(cs) < 0:
            return f"{','.join(map(str, cs))}:{k}"


def mixed() -> Iterator[str]:
    rng = random.Random(109)
    for i in range(SIZE):
        n = rng.randint(3, 5)
        yield f"mixed-{i}\tany\t{n}\t{';'.join(row(rng, n) for _ in range(rng.randint(5, 9)))}\n"


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(HERE.parent / "m70" / "cases.py"), str(out)], check=True)
    (out / "mixed.in").write_text("".join(mixed()))
    print(f"mixed: {SIZE} requests")


if __name__ == "__main__":
    main()
