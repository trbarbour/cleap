#!/usr/bin/env python3
"""Step M94 (doc/TASK-LEAN-AFTER-811.md): which failures stay failures when a row is added, after step M78's cleaning. Tried at random. Outside the build and CI.

    scripts/m94/trial.py [SYSTEMS]    two minutes for 200,000 systems

A model in Python of step M52's driver with step M78's cleaner, and not a proof. It counts failures that a row more repairs, by what happened to the cleaned rows, and prints the smallest
example of each kind that it met. `M94Tests` has such examples, worked out by the kernel."""
import importlib.util
import random
import sys
from collections import Counter
from collections.abc import Sequence
from itertools import permutations
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m78_compare", HERE.parent / "m78" / "compare.py")
assert spec and spec.loader
m78: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m78)

Row = tuple[list[int], int]


def clean(rows: Sequence[Row]) -> list[Row]:
    out: list[Row] = m78.WAYS["scaled"](list(rows))
    return out


def made(i: int, rows: list[Row]) -> list[Row] | None:
    if any(cs[i] not in (-1, 0, 1) for cs, _ in rows):
        return None
    free, uppers, lowers = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, 1, -1))
    return free + uppers + [([a + b for a, b in zip(l, u, strict=True)], j + k) for l, j in lowers for u, k in uppers]


def ends(rows: list[Row], order: Sequence[int], names: list[int], limit: int) -> bool:
    if not order:
        return True
    left = made(names.index(order[0]), rows)
    return left is not None and len(left) <= limit and ends(clean(left), order[1:], [n for n in names if n != order[0]], limit)


def some(kept: list[Row], n: int, limit: int) -> bool:
    return any(ends(kept, order, list(range(n)), limit) for order in permutations(range(1, n)))


def size(rows: list[Row]) -> tuple[int, int, int]:
    return len(rows), sum(abs(c) for cs, _ in rows for c in cs), sum(abs(k) for _, k in rows)


def main() -> None:
    pick = random.Random(94)
    counts: Counter[str] = Counter()
    least: dict[str, tuple[Any, ...]] = {}
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 200_000):
        n = pick.choice((2, 3, 3))
        numbers = pick.choice(((-2, -1, -1, 0, 0, 1, 1, 2), (-1, 0, 1), (-1, -1, 0, 1, 1)))
        rows = [([pick.choice(numbers) for _ in range(n)], pick.choice((-1, 0, 0, 1))) for _ in range(pick.randint(1, 5))]
        new = ([pick.choice(numbers) for _ in range(n)], pick.choice((-1, 0, 0, 1)))
        limit = pick.choice((2, 3, 4, 1000))
        old, more = clean(rows), clean([*rows, new])
        if some(old, n, limit):
            continue
        cap = not some(old, n, 1000) or "cap "
        cap = "" if cap is True else cap
        change = "same" if more == old or sorted(more) == sorted(old) else "included" if all(r in more for r in old) else "some rows left out"
        hidden = f"{n - 1} hidden"
        counts[f"{hidden}, {change}, {cap or 'coefficients'}: failures"] += 1
        if some(more, n, limit):
            kind = f"{hidden}, {change}, {cap or 'coefficients'}: repaired" + (", impossible row" if any(m78.impossible([r]) for r in more) else "")
            counts[kind] += 1
            example = (size([*old, new]), limit, old, new, more)
            if kind not in least or example < least[kind]:
                least[kind] = example
    for kind, count in sorted(counts.items()):
        print(f"{kind} {count}")
    for kind, found in sorted(least.items()):
        print(kind, *found[1:], sep="\n    ")


if __name__ == "__main__":
    main()
