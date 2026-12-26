#!/usr/bin/env python3
"""Step M57: the requests for `m57`, as PROTOCOL.md describes them.

    cases.py DIR

A line is a name, `any` or the requested value, the number of unknowns, and the guards as `coefficients:constant`, each at most 0."""
import importlib.util
import random
import sys
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
Row = tuple[list[int], int]


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


m33 = load("m33", "cases")
m45 = load("m45", "measure")


def line(name: str, value: int | None, n: int, rows: list[Row]) -> str:
    return f"{name}\t{'any' if value is None else value}\t{n}\t{';'.join(','.join(map(str, cs)) + f':{k}' for cs, k in rows)}\n"


def scaled(guards: Any, factor: Callable[[], int]) -> list[Row]:
    out: list[Row] = []
    for g in guards:
        f = factor()
        out.append(([f * c for c in g.coeffs], f * g.const))
        if g.equation:
            out.append(([-f * c for c in g.coeffs], -f * g.const))
    return out


def old33() -> Iterator[str]:
    for rs in m33.files().values():
        for r in rs:
            yield line(r.name, r.value, r.unknowns, scaled(r.guards, lambda: 1))


def old45() -> Iterator[str]:
    for rs in m45.requests().values():
        for r in rs:
            yield line(r.name, None, r.unknowns, r.guards)


def thousands() -> Iterator[str]:
    rnd = random.Random(5701)
    for i in range(1000):
        n = rnd.randint(2, 4)
        yield line(f"T:{i}", None, n, [([rnd.randint(-5000, 5000) for _ in range(n)], rnd.randint(-20000, 20000)) for _ in range(rnd.randint(3, 6))])


def multiplied() -> Iterator[str]:
    rnd = random.Random(5702)
    for i, (n, gs) in enumerate(m33.systems("equalities")):
        if i < 300:
            yield line(f"X:{i}", None, n, scaled(gs, lambda: rnd.randint(2, 500)))


def long() -> Iterator[str]:
    rnd = random.Random(5703)
    for n in (4, 8, 12, 16):
        for digits in (8, 32, 128, 512):
            top = 2 ** digits - 1
            for i in range(20):
                yield line(f"L:{n}:{digits}:{i}", None, n, [([rnd.randint(-top, top) for _ in range(n)], rnd.randint(-top, top)) for _ in range(n)])


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name, make in (("m33", old33), ("m45", old45), ("thousands", thousands), ("scaled", multiplied), ("long", long)):
        lines = list(make())
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
