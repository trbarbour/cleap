#!/usr/bin/env python3
"""Step M92: the requests for `m92`, as PROTOCOL.md describes them.

    cases.py DIR

The format is step M46's, and the ordinary systems come from step M34's generator."""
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


def drawn(letter: str, seed: int, systems: int, unknowns: tuple[int, int], guards: tuple[int, int], c: int, k: int, equations: int = 0) -> Iterator[tuple[int, list[Row]]]:
    for r in m34.draw(m34.Shape(letter, seed, systems, unknowns, guards, c, k, equations)):
        yield r.unknowns, r.guards


def plain() -> Iterator[tuple[int, list[Row]]]:
    return drawn("P", 9201, 3000, (3, 5), (4, 7), 9, 40)


def equal() -> Iterator[tuple[int, list[Row]]]:
    return drawn("E", 9202, 1000, (3, 4), (3, 4), 5, 15, 1)


def long(seed: int, most: int, c: int, k: int) -> Iterator[tuple[int, list[Row]]]:
    rnd = random.Random(seed)
    for _ in range(1000):
        n = rnd.randint(2, most)
        yield n, [([signed(rnd, c) for _ in range(n)], signed(rnd, k)) for _ in range(rnd.randint(3, 6))]


def stretched() -> Iterator[tuple[int, list[Row]]]:
    rnd = random.Random(9205)
    for n, rows in drawn("S", 92050, 500, (3, 4), (3, 4), 5, 15, 1):
        by = [1 + rnd.getrandbits(rnd.randint(1, 60)) for _ in rows]
        yield n, [([m * c for c in cs], m * k) for m, (cs, k) in zip(by, rows, strict=True)]


def joined(seed: int, bits: int, times: int) -> Iterator[tuple[int, list[Row]]]:
    """The last guard is the negated sum of the others, each with its multiplier, and 1 more. So together they say `1 ≤ 0`."""
    rnd = random.Random(seed)
    for _ in range(500):
        n = rnd.randint(2, 4)
        rows = [([signed(rnd, bits) for _ in range(n)], signed(rnd, bits)) for _ in range(rnd.randint(2, 4))]
        by = [1 + rnd.getrandbits(rnd.randint(1, times)) for _ in rows]
        last = [-sum(m * cs[j] for m, (cs, _) in zip(by, rows, strict=True)) for j in range(n)]
        yield n, [*rows, (last, 1 - sum(m * k for m, (_, k) in zip(by, rows, strict=True)))]


def huge() -> Iterator[tuple[int, list[Row]]]:
    rnd = random.Random(9208)
    for n, rows in drawn("H", 92080, 300, (3, 5), (4, 7), 9, 40):
        i = rnd.randrange(len(rows))
        bits = rnd.randint(100, 400)
        yield n, [(cs, rnd.choice((-1, 1)) * (1 << (bits - 1) | rnd.getrandbits(bits - 1)) if j == i else k) for j, (cs, k) in enumerate(rows)]


SETS: dict[str, Callable[[], Iterator[tuple[int, list[Row]]]]] = {
    "plain": plain,
    "equal": equal,
    "long3": lambda: long(9203, 4, 40, 45),
    "longer": lambda: long(9204, 5, 64, 70),
    "stretched3": stretched,
    "joined3": lambda: joined(9206, 48, 32),
    "joined4": lambda: joined(9207, 64, 48),
    "huge": huge,
}


def main() -> None:
    out = Path(sys.argv[1])
    for name, make in SETS.items():
        lines = [m46.line(f"{name}:{i}", None, n, rows) for i, (n, rows) in enumerate(make())]
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
