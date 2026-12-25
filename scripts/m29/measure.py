#!/usr/bin/env python3
"""Step M29 (doc/TASK-LEAN-AFTER-554.md): does taking out one hidden unknown give a finite range on the generated requests? Outside the build and CI.

    measure.py      seconds; needs no package and nothing that was built

The requests are the 58 of `scripts/m25/certificates.tsv`, which step M17 left open; 45 of them have an unknown without a bound. For each the rows
are drawn again by step M25's `propose.py`, with the two rows of the requested value. An unknown other than the first can be taken out where its
coefficients are 0, 1 and -1. Then the others have a finite range exactly when a sum of the projected rows gives each of them a side, or nothing
satisfies those rows even in fractions. The same is asked after several unknowns are taken out one after another. All of it is exact arithmetic."""
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "../m25"))
import propose  # type: ignore[import-not-found]  # noqa: E402

Row = tuple[list[int], int]


def project(rows: list[Row], i: int) -> list[Row] | None:
    """The rows without the unknown i, or None where a coefficient isn't supported."""
    if any(cs[i] not in (-1, 0, 1) for cs, _ in rows):
        return None
    free, lower, upper = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, -1, 1))
    return free + upper + [([a + b for a, b in zip(l, u, strict=True)], k + m) for l, k in lower for u, m in upper]


def finite(n: int, rows: list[Row]) -> bool:
    return propose.fraction(n, rows) is None or all(propose.multipliers(n, rows, i) is not None for i in range(n))


def after(n: int, rows: list[Row], first: bool = True) -> int | None:
    """The least number of unknowns to take out, one at least, for a finite range of the others. The first unknown stays."""
    if not first and finite(n, rows):
        return 0
    counts = [after(n - 1, p, False) for i in range(1, n) if (p := project(rows, i)) is not None]
    return min((c + 1 for c in counts if c is not None), default=None)


def main() -> None:
    systems = {name: propose.draw(*recipe) for name, recipe in propose.RECIPES.items()}
    counts: Counter[tuple[str, str]] = Counter()
    for text in (HERE / "../m25/certificates.tsv").open():
        name, value, kind = text.split("\t")[:3]
        which, index = name.split(":")
        n, guards = systems[which][int(index)]
        rows = [(list(cs), k) for cs, k in guards] + [([1] + [0] * (n - 1), -int(value)), ([-1] + [0] * (n - 1), int(value))]
        assert (kind == "box") == finite(n, rows), name
        units = any(project(rows, i) is not None for i in range(1, n))
        least = after(n, rows)
        counts[kind, "no unknown can be taken out" if not units else "no finite range" if least is None else f"finite after {least}"] += 1
        if kind == "unbounded" and least is not None:
            print(f"{name} at {value}: finite after {least}")
    for (kind, reply), k in sorted(counts.items()):
        print(f"{k:3}  {kind}: {reply}")


if __name__ == "__main__":
    main()
