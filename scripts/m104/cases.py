#!/usr/bin/env python3
"""Step M104: the requests for `m104`, as PROTOCOL.md describes them.

    cases.py DIR

The format and the laws are step M92's."""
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


m92 = load("m92", "cases")
signed: Callable[[random.Random, int], int] = m92.signed
Row = tuple[list[int], int]
Systems = Iterator[tuple[int, list[Row]]]


def small(seed: int, size: int, unknowns: tuple[int, int] = (3, 5), guards: tuple[int, int] = (4, 7)) -> Systems:
    result: Systems = m92.drawn("P", seed, size, unknowns, guards, 9, 40)
    return result


def equal(seed: int) -> Systems:
    result: Systems = m92.drawn("E", seed, 500, (3, 4), (3, 4), 5, 15, 1)
    return result


def long(seed: int, most: int, c: int, k: int) -> Systems:
    rnd = random.Random(seed)
    for _ in range(500):
        n = rnd.randint(2, most)
        yield n, [([signed(rnd, c) for _ in range(n)], signed(rnd, k)) for _ in range(rnd.randint(3, 6))]


def joined(seed: int, bits: int, times: int) -> Systems:
    """The last guard is the negated sum of the others, each with its multiplier, and 1 more. So together they say `1 ≤ 0`."""
    rnd = random.Random(seed)
    for _ in range(300):
        n = rnd.randint(2, 4)
        rows = [([signed(rnd, bits) for _ in range(n)], signed(rnd, bits)) for _ in range(rnd.randint(2, 4))]
        by = [1 + rnd.getrandbits(rnd.randint(1, times)) for _ in rows]
        last = [-sum(m * cs[j] for m, (cs, _) in zip(by, rows, strict=True)) for j in range(n)]
        yield n, [*rows, (last, 1 - sum(m * k for m, (_, k) in zip(by, rows, strict=True)))]


def huge(seed: int) -> Systems:
    rnd = random.Random(seed)
    for n, rows in small(10 * seed, 300):
        i = rnd.randrange(len(rows))
        bits = rnd.randint(100, 400)
        yield n, [(cs, rnd.choice((-1, 1)) * (1 << (bits - 1) | rnd.getrandbits(bits - 1)) if j == i else k) for j, (cs, k) in enumerate(rows)]


SETS: dict[str, Callable[[], Systems]] = {
    "t_plain": lambda: small(10401, 1500),
    "t_equal": lambda: equal(10402),
    "t_long": lambda: long(10403, 4, 40, 45),
    "t_joined": lambda: joined(10404, 48, 32),
    "plain": lambda: small(10411, 1500),
    "equal": lambda: equal(10412),
    "long": lambda: long(10413, 4, 40, 45),
    "broad": lambda: small(10415, 300, (5, 6), (8, 10)),
    "longer": lambda: long(10416, 5, 64, 70),
    "joined5": lambda: joined(10417, 64, 48),
    "huge": lambda: huge(10418),
}


def main() -> None:
    out = Path(sys.argv[1])
    for name, make in SETS.items():
        lines = [m92.m46.line(f"{name}:{i}", None, n, rows) for i, (n, rows) in enumerate(make())]
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
