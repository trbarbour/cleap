#!/usr/bin/env python3
"""Step M181: the held-out queries, drawn like step M173's set `strange`, but as queries of the source. `python3 held.py > HeldFirst.lean` writes them, and `measure.py` reads QUERIES.

A query has a public number `p`, which is added to its first guard, and private numbers `a`, `b`, …. `drawn` has one list of guards, `forked` two of them as alternatives. `missed` isn't held out: it is the one stream of `strange` where the
search of `#logic_neg_find` ended without an answer and the quick look saw a solution."""

from __future__ import annotations

import random
from dataclasses import dataclass

SEED = 181
Row = tuple[tuple[int, ...], int]
"""`(cs, k)` says `cs · x + k ≤ 0`."""


@dataclass(frozen=True)
class Query:
    name: str
    unknowns: str
    alternatives: tuple[tuple[Row, ...], ...]
    inputs: tuple[int, ...]

    def holds(self, p: int, alternative: int, numbers: dict[str, int]) -> bool:
        rows = self.alternatives[alternative]
        return all(sum(c * numbers[x] for c, x in zip(cs, self.unknowns, strict=True)) + k + (p if j == 0 else 0) <= 0 for j, (cs, k) in enumerate(rows))

    def result(self, numbers: dict[str, int]) -> int:
        return numbers[self.unknowns[0]] + numbers[self.unknowns[-1]]


def rows(pick: random.Random, n: int, many: int) -> tuple[Row, ...]:
    """One to four unknowns in a row, coefficients up to 7. A row that no numbers satisfy by itself is drawn again."""
    out: list[Row] = []
    while len(out) < many:
        cs = [0] * n
        for a in pick.sample(range(n), pick.randint(1, min(4, n))):
            cs[a] = pick.choice((-7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7))
        k = pick.randint(-15, 15)
        if min(cs) < 0 or k <= 0:
            out.append((tuple(cs), k))
    return tuple(out)


def queries() -> tuple[Query, ...]:
    pick = random.Random(SEED)
    out = []
    for i in range(28):
        n = pick.randint(3, 7)
        out.append(Query(f"drawn{i}", "abcdefg"[:n], (rows(pick, n, pick.randint(6, 12)),), (0, 9, 30)))
    for i in range(10):
        n = pick.randint(3, 6)
        out.append(Query(f"forked{i}", "abcdefg"[:n], (rows(pick, n, pick.randint(5, 9)), rows(pick, n, pick.randint(5, 9))), (0, 9, 30)))
    missed = (((-6, 0, 0, 0, 0, 0), 9), ((-3, 0, 0, -6, 0, 0), 13), ((-5, 6, -4, 0, -2, 0), -2), ((0, -2, -1, 0, 0, 0), 6), ((0, 6, 0, -6, 0, 0), 13), ((-7, 0, 3, 4, 0, -3), 15), ((-4, 0, -3, 0, -2, -7), 13), ((0, -2, 0, -6, -6, 7), -14))
    return *out, Query("missed", "abcdef", (missed,), (0, 1))


QUERIES = queries()


def side(terms: list[str]) -> str:
    return " + ".join(terms) or "0"


def guard(unknowns: str, row: Row, first: bool) -> str:
    cs, k = row

    def part(sign: int) -> list[str]:
        return [x if c * sign == 1 else f"{c * sign} * {x}" for c, x in zip(cs, unknowns, strict=True) if c * sign > 0] + ([str(k * sign)] if k * sign > 0 else [])

    return f"atom!({side(part(1) + ['p'] * first)} ≤ {side(part(-1))}) &> "


def source(q: Query) -> str:
    lists = ["".join(guard(q.unknowns, r, j == 0) for j, r in enumerate(rs)) + f"Cleap.Std.add {q.unknowns[0]} {q.unknowns[-1]}" for rs in q.alternatives]
    lets = "; ".join(f"let {x} : N := free" for x in "p" + q.unknowns)
    body = lists[0] if len(lists) == 1 else " <|>\n  ".join(f"({x})" for x in lists)
    rules = "guardAtom, letFree, guardsClash" + ", alternatives" * (len(lists) > 1)
    return f"@[logic] def {q.name} : N :=\n  {lets}\n  {body}\n#logic_graph {q.name} public p\n#logic_neg_table {q.name} rules [{rules}]\n"


HEAD = """import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-! # The held-out queries of step M181, written by `held.py`. -/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M181.Held

"""

if __name__ == "__main__":
    print(HEAD + "\n".join(map(source, QUERIES)) + "\nend M181.Held")
