#!/usr/bin/env python3
"""Step REP60: which of five tests decide when the two programs have environments of their own.

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP60.md. The theorems are in Cleap/Bridge/REP60Envs.lean,
REP60Alone.lean and Cleap/Tests/REP60Which.lean. This program shares no code with them. It uses the trees of
scripts/rep42/uses.py, where two programs agree under a client exactly if they have the same tree.

A program is an environment of one bit and a piece. A client is a word: `0` asks for `x` and `y` runs the piece. For the
tests with one `y` a shared result shows the same. The search is finite: it can refute that a set decides, and prove
nothing.

    python3 scripts/rep60/envs.py     about 11 seconds
"""
from __future__ import annotations

import sys
from itertools import combinations
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep42"))
from uses import Field, Piece, Trees, pieces, show  # noqa: E402

TESTS: Final = {"x": "0", "y": "y", "(x, y)": "0y", "(y, x)": "y0", "rerun": "yy"}
MORE: Final = ("yyy", "yy0", "y0y", "0yy")  # more clients, to see that nothing else tells two programs apart
LEAST: Final = [{"x", "(y, x)", "rerun"}, {"x", "y", "(x, y)", "(y, x)"}, {"y", "(x, y)", "(y, x)", "rerun"}]
Program = tuple[Field, Piece]


def same(v: bool) -> Field:
    """One toss, and always `v`."""
    return (0, v, v)


def own(p: Piece) -> Piece:
    return ("coin", p, p)


def ask(p: Piece) -> Piece:
    return (0, p, p)


# The pairs of the theorems, with the tests that tell them apart.
RESULT: Final[Piece] = ("coin", own(False), own(True))
LATE: Final[Piece] = ("coin", ask(False), ask(True))
PAIRS: Final[list[tuple[set[str], Program, Program]]] = [
    ({"x", "y"}, (same(True), own(True)), ((0, (1, True, True), (1, True, True)), ask(True))),
    ({"x", "(x, y)"}, ((0, (1, False, False), (1, True, True)), own(ask(True))),
     ((0, (1, False, True), (1, False, True)), ask(own(True)))),
    ({"x", "rerun"}, (True, own(True)), (same(True), ask(True))),
    ({"y", "rerun"}, ((0, False, True), ask(False)), ((0, False, True), False)),
    ({"(x, y)", "rerun"}, (same(True), ask(RESULT)), (same(True), own(LATE))),
    ({"(y, x)"}, ((0, False, True), ask(own(False))), ((0, False, True), own(ask(False)))),
]


def environments(size: int, coins: int) -> list[Field]:
    """All trees with at most `size` tosses in all, up to the names of the coins."""
    def of(n: int, used: frozenset[int]) -> list[Field]:
        if n == 0:
            return [False, True]
        return [(c, a, b) for c in range(coins) if c not in used and all(k in used for k in range(c))
                for i in range(n) for a in of(i, used | {c}) for b in of(n - 1 - i, used | {c})]
    return [f for n in range(size + 1) for f in of(n, frozenset())]


def main() -> None:
    trees = Trees()

    def sees(p: Program) -> tuple[int, ...]:
        return tuple(show(trees, (p[0],), p[1], c) for c in (*TESTS.values(), *MORE))

    for told, p, q in PAIRS:
        a, b = sees(p), sees(q)
        assert {t for i, t in enumerate(TESTS) if a[i] != b[i]} == told, told
    print(f"{len(PAIRS)} pairs are told apart by exactly the tests that the theorems name")

    programs: list[Program] = [(f, p) for f in environments(3, 3) for p in pieces(3, 1, (False, True))]
    programs += [p for _, *both in PAIRS for p in both]
    classes = {sees(p) for p in programs}
    names = list(TESTS)
    decide: list[set[str]] = []
    for size in range(len(names) + 1):
        for chosen in combinations(range(len(names)), size):
            if len({tuple(c[i] for i in chosen) for c in classes}) == len(classes):
                decide.append({names[i] for i in chosen})
    least = [s for s in decide if not any(t < s for t in decide)]
    assert len(least) == len(LEAST) and all(s in LEAST for s in least)
    print(f"{len(programs)} programs, {len(classes)} classes under {len(TESTS) + len(MORE)} clients.",
          "Minimal sets that decide:", *(sorted(s) for s in least))


if __name__ == "__main__":
    main()
