#!/usr/bin/env python3
"""Step M66: the requests for `m66`, as PROTOCOL.md describes them.

    cases.py DIR

The format and the first five sets are step M46's."""
import importlib.util
import random
import sys
from collections.abc import Iterator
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


m46 = load("m46", "cases")


def signed(rnd: random.Random, bits: int) -> int:
    """The length is even over 0 to `bits`, so short and long numbers meet."""
    return rnd.choice((-1, 1)) * rnd.getrandbits(rnd.randint(0, bits)) if bits else 0


def long() -> Iterator[str]:
    rnd = random.Random(6601)
    for i in range(500):
        n = rnd.randint(2, 4)
        yield m46.line(f"L:{i}", None, n, [([signed(rnd, 40) for _ in range(n)], signed(rnd, 45)) for _ in range(rnd.randint(3, 6))])


def stretched() -> Iterator[str]:
    rnd = random.Random(6602)
    for i, (n, gs) in enumerate(m46.m33.systems("equalities")):
        if i < 500:
            yield m46.line(f"S:{i}", None, n, m46.scaled(gs, lambda: 1 + rnd.getrandbits(rnd.randint(1, 60))))


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for name, make in (("m33", m46.old33), ("m45", m46.old45), ("parts", m46.parts), ("thousands", m46.thousands), ("scaled", m46.multiplied),
                       ("long", long), ("stretched", stretched)):
        lines = list(make())
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
