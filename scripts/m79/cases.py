#!/usr/bin/env python3
"""Step M79: the unseen requests for `m79`, as PROTOCOL.md describes them.

    cases.py DIR

It writes them in the form of `scripts/m34/cases.py`, whose generator it uses. The training sets come from the scripts of steps M30, M34, M40 and M62."""
import importlib.util
import random
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
sys.modules["m34cases"] = m34
spec.loader.exec_module(m34)

SEED = 7900
"""Letter, systems, unknowns, guards, largest coefficient, largest constant, equations."""
SHAPES: dict[str, list[tuple[str, int, tuple[int, int], tuple[int, int], int, int, int]]] = {
    "close": [("Ca", 3000, (3, 5), (4, 7), 5, 10, 0), ("Cb", 3000, (3, 5), (4, 7), 5, 40, 0)],
    "between": [("Ma", 3000, (3, 5), (4, 7), 5, 150, 0), ("Mb", 3000, (3, 5), (4, 7), 5, 500, 0)],
    "remote": [("Ra", 2000, (3, 5), (4, 7), 5, 2000, 0), ("Rb", 2000, (3, 5), (4, 7), 5, 5000, 0)],
    "more": [("O", 3000, (6, 7), (6, 9), 5, 40, 0)],
    "large": [("L", 3000, (3, 5), (4, 7), 25, 100, 0)],
    "equal": [("E", 5000, (3, 4), (3, 4), 5, 15, 1)],
}


def corners() -> Iterator[str]:
    """A known solution has its largest number next to a side: 2 ^ i just above it in every second system, 2 ^ i - 1 just in it in the others. The other numbers are at most 2.."""
    rnd = random.Random(SEED + 99)
    for i in range(1500):
        n = rnd.randint(3, 5)
        y = [rnd.randint(0, 2) for _ in range(n)]
        y[rnd.randrange(n)] = 2 ** rnd.randint(1, 7) - (i % 2)
        rows = []
        for _ in range(n + 1):
            cs = [rnd.randint(-5, 5) for _ in y]
            rows.append((cs, -sum(c * x for c, x in zip(cs, y, strict=True))))
        yield m34.Request(f"B:{i}", n, rows).line()


def main() -> None:
    out = Path(sys.argv[1])
    seed = SEED
    for name, shapes in SHAPES.items():
        lines = []
        for letters, systems, unknowns, guards, c, k, equations in shapes:
            seed += 1
            lines += [r.line() for r in m34.draw(m34.Shape(letters, seed, systems, unknowns, guards, c, k, equations))]
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")
    lines = list(corners())
    (out / "edge.in").write_text("".join(lines))
    print(f"edge: {len(lines)} requests")


if __name__ == "__main__":
    main()
