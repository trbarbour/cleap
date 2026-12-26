#!/usr/bin/env python3
"""Step M62: the requests for `m62`, as PROTOCOL.md describes them.

    cases.py DIR

It writes the training sets and the unseen ones, in the form of `scripts/m34/cases.py`."""
import importlib.util
import random
import sys
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
sys.modules["m34cases"] = m34
spec.loader.exec_module(m34)

type Row = tuple[list[int], int]
type Request = tuple[str, int, list[Row]]


def drawn(letters: str, seed: int, systems: int, k: int, c: int = 5) -> list[Request]:
    return [(r.name, r.unknowns, r.guards) for r in m34.draw(m34.Shape(letters, seed, systems, (3, 5), (4, 7), c, k))]


def scaled(requests: Iterable[Request], letter: str, factor: Callable[[], int]) -> list[Request]:
    """Each guard is multiplied by its own `factor()`."""
    out = []
    for name, n, rows in requests:
        fs = [factor() for _ in rows]
        out.append((letter + name[1:], n, [([f * c for c in cs], f * k) for f, (cs, k) in zip(fs, rows, strict=True)]))
    return out


def sparse(rnd: random.Random) -> Iterable[Request]:
    for i in range(2000):
        y = [0] * 6
        for j in rnd.sample(range(6), rnd.randint(1, 2)):
            y[j] = rnd.randint(10, 200)
        rows: list[Row] = []
        for slack in [0] + [rnd.randint(0, 3) for _ in range(rnd.randint(4, 5))]:
            cs = [rnd.randint(-5, 5) for _ in y]
            rows.append((cs, -slack - sum(c * x for c, x in zip(cs, y, strict=True))))
        cs, k = rows[0]
        yield f"S:{i}", 6, [*rows, ([-c for c in cs], -k)]


def training() -> dict[str, list[Request]]:
    return {f"train{k}": drawn(f"T{k}-", 6210 + i, 3000, k) for i, k in enumerate((30, 100, 300, 1000, 3000))}


def unseen() -> dict[str, list[Request]]:
    rnd = random.Random(6230)
    base = drawn("Ba", 6223, 2000, 30) + drawn("Bb", 6224, 2000, 1000)
    equation = [(r.name, r.unknowns, r.guards) for r in m34.draw(m34.Shape("Q", 6226, 4000, (3, 4), (3, 4), 5, 10, 1))]
    return {"middle": [r for i, k in enumerate((60, 200, 600)) for r in drawn(f"M{k}-", 6220 + i, 2000, k)], "base": base,
            "rows": scaled(base, "R", lambda: rnd.randint(2, 60)), "whole": scaled(base, "W", lambda: 100), "steep": drawn("P", 6225, 4000, 200, 20),
            "sparse": list(sparse(random.Random(6231))), "equation": equation}


def main() -> None:
    out = Path(sys.argv[1])
    for name, requests in (training() | unseen()).items():
        (out / f"{name}.in").write_text("".join(m34.Request(*r).line() for r in requests))
        print(f"{name}: {len(requests)} requests")


if __name__ == "__main__":
    main()
