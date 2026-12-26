#!/usr/bin/env python3
"""Step M83: the requests for `m83`, as PROTOCOL.md describes them.

    cases.py DIR

DIR/m63 must have step M63's requests with `open.in`, as `scripts/m63/run.sh` makes them. The other sets are step M66's, and three new ones."""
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
m66 = load("m66", "cases")
signed = m66.signed
OLD = ("open", "m33", "m45", "parts", "scaled", "tens", "thousands")


def long2() -> Iterator[str]:
    rnd = random.Random(8301)
    for i in range(1000):
        n = rnd.randint(2, 4)
        yield m46.line(f"L2:{i}", None, n, [([signed(rnd, 40) for _ in range(n)], signed(rnd, 45)) for _ in range(rnd.randint(3, 6))])


def stretched2() -> Iterator[str]:
    rnd = random.Random(8302)
    for i, (n, gs) in enumerate(m46.m33.systems("equalities")):
        if 500 <= i < 1000:
            yield m46.line(f"S2:{i}", None, n, m46.scaled(gs, lambda: 1 + rnd.getrandbits(rnd.randint(1, 60))))


def joined() -> Iterator[str]:
    """The last guard is the negated sum of the others, each with its multiplier, and 1 more. So together they say `1 ≤ 0`."""
    rnd = random.Random(8303)
    for i in range(500):
        n = rnd.randint(2, 4)
        rows = [([signed(rnd, 48) for _ in range(n)], signed(rnd, 48)) for _ in range(rnd.randint(2, 4))]
        by = [1 + rnd.getrandbits(rnd.randint(1, 32)) for _ in rows]
        last = [-sum(m * r[0][j] for m, r in zip(by, rows, strict=True)) for j in range(n)]
        rows.append((last, 1 - sum(m * r[1] for m, r in zip(by, rows, strict=True))))
        yield m46.line(f"J:{i}", None, n, rows)


def main() -> None:
    out = Path(sys.argv[1])
    for name in OLD:
        (out / f"{name}.in").write_text((out / "m63" / f"{name}.in").read_text())
    for name, make in (("long", m66.long), ("stretched", m66.stretched), ("long2", long2), ("stretched2", stretched2), ("joined", joined)):
        (out / f"{name}.in").write_text("".join(make()))
    for path in sorted(out.glob("*.in")):
        print(f"{path.stem}: {len(path.read_text().splitlines())} requests")


if __name__ == "__main__":
    main()
