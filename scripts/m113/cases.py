#!/usr/bin/env python3
"""Step M113: the requests for `m113`, as PROTOCOL.md describes them.

    cases.py DIR

The laws are step M92's, with new seeds, and the ordinary systems come from step M34's generator."""
import importlib.util
import random
import sys
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
m34 = load("m34", "cases")
m46 = load("m46", "cases")
signed: Callable[[random.Random, int], int] = load("m66", "cases").signed
Row = tuple[list[int], int]
System = tuple[int, list[Row]]


def drawn(letter: str, seed: int, systems: int, unknowns: tuple[int, int], guards: tuple[int, int], c: int, k: int, equations: int = 0) -> Iterator[System]:
    for r in m34.draw(m34.Shape(letter, seed, systems, unknowns, guards, c, k, equations)):
        yield r.unknowns, r.guards


def full(seed: int, most: int, c: int, k: int) -> Iterator[System]:
    rnd = random.Random(seed)
    for _ in range(1000):
        n = rnd.randint(2, most)
        yield n, [([signed(rnd, c) for _ in range(n)], signed(rnd, k)) for _ in range(rnd.randint(3, 6))]


def stretched(seed: int) -> Iterator[System]:
    rnd = random.Random(seed)
    for n, rows in drawn("S", seed * 10, 500, (3, 4), (3, 4), 5, 15, 1):
        by = [1 + rnd.getrandbits(rnd.randint(1, 60)) for _ in rows]
        yield n, [([m * c for c in cs], m * k) for m, (cs, k) in zip(by, rows, strict=True)]


def wide(seed: int) -> Iterator[System]:
    rnd = random.Random(seed)
    for _ in range(300):
        n = rnd.randint(8, 12)
        rows: list[Row] = []
        for _ in range(rnd.randint(5, 8)):
            at = set(rnd.sample(range(n), rnd.randint(2, 3)))
            rows.append(([rnd.choice((-1, 1)) * rnd.randint(1, 9) if j in at else 0 for j in range(n)], rnd.randint(-40, 40)))
        yield n, rows


SETS: dict[str, Callable[[], Iterator[System]]] = {
    "plain": lambda: drawn("P", 11311, 2000, (3, 5), (4, 7), 9, 40),
    "equal": lambda: drawn("E", 11312, 1000, (3, 4), (3, 4), 5, 15, 1),
    "medium": lambda: full(11313, 4, 16, 20),
    "long": lambda: full(11314, 4, 40, 45),
    "longer": lambda: full(11315, 5, 64, 70),
    "stretched": lambda: stretched(11316),
    "wide": lambda: wide(11317),
}


def main() -> None:
    out = Path(sys.argv[1])
    for name, make in SETS.items():
        lines = [m46.line(f"{name}:{i}", None, n, rows) for i, (n, rows) in enumerate(make())]
        (out / f"{name}.in").write_text("".join(lines))
        (out / f"{name}-first.in").write_text("".join(lines[:500]))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
