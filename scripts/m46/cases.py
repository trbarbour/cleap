#!/usr/bin/env python3
"""Step M46: the requests for `m46`, as PROTOCOL.md describes them.

    cases.py DIR

A line is a name, `any` or the requested value, the number of unknowns, and the guards as `coefficients:constant`, each at most 0."""
import importlib.util
import random
import sys
from collections.abc import Iterator
from itertools import islice, product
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


def scaled(guards: Any, factor: Any) -> list[Row]:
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


def parts() -> Iterator[str]:
    for rs in m45.requests().values():
        for r in rs:
            for i in range(1, r.unknowns):
                for d in (2, 3, 4):
                    if all(cs[i] in (0, d, -d) for cs, _ in r.guards):
                        for c in islice(product(range(d), repeat=r.unknowns - 1), 4):
                            rows = m45.case_rows(r.guards, i, d, c)
                            if rows:
                                yield line(f"{r.name}/{i}/{d}/{''.join(map(str, c))}", None, r.unknowns - 1, rows)


def thousands() -> Iterator[str]:
    rnd = random.Random(4601)
    for i in range(1000):
        n = rnd.randint(2, 4)
        yield line(f"T:{i}", None, n, [([rnd.randint(-5000, 5000) for _ in range(n)], rnd.randint(-20000, 20000)) for _ in range(rnd.randint(3, 6))])


def multiplied() -> Iterator[str]:
    rnd = random.Random(4602)
    for i, (n, gs) in enumerate(m33.systems("equalities")):
        if i < 300:
            yield line(f"X:{i}", None, n, scaled(gs, lambda: rnd.randint(2, 500)))


def family(c: int) -> str:
    return line(f"family:{c}", None, 2, [([2 * c, -2 * c], -c), ([-2 * c, 2 * c], c)])


GIANT = line("giant", None, 2, [([10 ** 9, 1 - 10 ** 9], 1), ([-2, 3], -7), ([3, -2], -5)])


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name, make in (("m33", old33), ("m45", old45), ("parts", parts), ("thousands", thousands), ("scaled", multiplied)):
        lines = list(make())
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")
    for e in range(7):
        (out / f"family-{10 ** e}.in").write_text(family(10 ** e))
    (out / "giant.in").write_text(GIANT)


if __name__ == "__main__":
    main()
