#!/usr/bin/env python3
"""Step M150: made requests with a chosen share of numbers that aren't zero, as lines for Runs.lean.

    dense.py OUT

Every guard says that a sum with positive coefficients is below zero. Line i adds guard i + 1 to the line before, so the last line has a contradiction."""
import sys
from pathlib import Path

LINES = 24


def made(name: str, n: int, every: int) -> str:
    """One number in `every` isn't zero, at other places in each guard."""
    rows = [([1 + (5 * i + 3 * j) % 7 if (i * 7 + j) % every == 0 else 0 for j in range(n)], 1 + i % 3) for i in range(LINES + 1)]
    lines = []
    (cs, k), before = rows[0], "r0"
    for i, (ds, m) in enumerate(rows[1:]):
        cs, k = [c + d for c, d in zip(cs, ds, strict=True)], k + m
        lines.append((before, i, cs, k))
        before = f"l{i}"
    asked = ";".join(f"{','.join(map(str, c))}:{b}" for c, b in rows)
    return "\t".join([name, str(n), asked, show(lines)])


def show(lines: list[tuple[str, int, list[int], int]]) -> str:
    """In the form of step M121's corpus."""
    said = [f"1{before}+1r{i + 1}={','.join(map(str, cs))}:{k}" for before, i, cs, k in lines]
    return ";".join([*said, f"!l{len(lines) - 1}"])


def main() -> None:
    requests = [(f"dense-{n}-1in{every}", n, every) for n, every in [(64, 16), (64, 4), (64, 2), (64, 1), (16, 1)]]
    Path(sys.argv[1]).write_text("".join(made(*r) + "\n" for r in requests), encoding="utf-8")


if __name__ == "__main__":
    main()
