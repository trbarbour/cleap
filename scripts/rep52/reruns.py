#!/usr/bin/env python3
"""Step REP52: two runs, and the result before `x` (doc/reports/REPORT-REP52.md).

A second reading of `two_tests`, with the trees of step REP42 (scripts/rep42/uses.py), which share no code with Lean.
A client is a word: `y` runs the piece and `0` asks for `x`. `yy` is the test with two runs, `y0` is `(y, x)`.

    python3 scripts/rep52/reruns.py            pieces with at most 4 questions, under a minute
    python3 scripts/rep52/reruns.py --large    at most 5 questions, some minutes

Every claim is an assertion. What the search only observes, about three runs, is printed as such.
"""

import argparse
import itertools
import sys
from pathlib import Path
from typing import Dict, FrozenSet, Iterable, List, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep42"))
from uses import ONE, F, Piece, T, Trees, pieces, show  # noqa: E402

CLIENTS = ["y", "0y", "y0", "yy", "yy0", "y0y", "0yy", "yyy"]
TESTS = ["yy", "y", "0y", "y0"]
Table = List[Tuple[int, Piece, Dict[str, int]]]


def table(ps: List[Piece]) -> Table:
    """What each client sees of each piece, in each environment of step REP42."""
    rows: Table = []
    for n, env in enumerate(ONE):
        trees = Trees()
        rows += [(n, p, {c: show(trees, env, p, c) for c in CLIENTS}) for p in ps]
    return rows


def missed(rows: Table, given: Iterable[str]) -> Dict[str, Tuple[int, Piece, Piece]]:
    """The clients that tell apart two pieces that agree under all the given ones, each with such a pair."""
    given = list(given)
    first: Dict[tuple, Tuple[Piece, Dict[str, int]]] = {}
    found: Dict[str, Tuple[int, Piece, Piece]] = {}
    for n, p, seen in rows:
        q, other = first.setdefault((n, *(seen[c] for c in given)), (p, seen))
        for c in CLIENTS:
            if seen[c] != other[c]:
                found.setdefault(c, (n, q, p))
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--large", action="store_true")
    size = 5 if parser.parse_args().large else 4
    ps = pieces(size, 1, [F, T])
    rows = table(ps)
    # The pair of step REP18 that `y` and `y0` don't tell apart. It is larger than the pieces of the search.
    result = ("coin", ("coin", F, F), ("coin", T, T))
    early: Piece = (0, F, result)
    late: Piece = ("coin", ("coin", (0, F, F), (0, T, T)), ("coin", (0, F, F), (0, T, T)))
    trees = Trees()
    rows += [(-1, p, {c: show(trees, ((0, T, T),), p, c) for c in CLIENTS}) for p in (early, late)]
    print(f"{len(ps)} pieces with at most {size} questions, {len(ONE)} environments")

    def decides(s: FrozenSet[str]) -> bool:
        return "y0" in s and ("yy" in s or {"y", "0y"} <= s)

    for r in range(len(TESTS) + 1):
        for chosen in itertools.combinations(TESTS, r):
            assert (not missed(rows, chosen)) == decides(frozenset(chosen)), chosen
    print("ok: of the four tests, a set decides exactly if it has y0, and yy or both of y and 0y")

    # Three runs instead of two.
    assert "y0" in missed(rows, ["yyy"])
    print("ok: three runs miss y0")
    for given in (["yyy"], ["yyy", "y0"], ["yy", "y"]):
        print("observed, not proved:", " and ".join(given), "miss", ", ".join(sorted(missed(rows, given))) or "nothing")


if __name__ == "__main__":
    main()
