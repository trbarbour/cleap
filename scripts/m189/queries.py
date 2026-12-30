"""Step M189: capped desks whose second kind of offer needs a long search.

A desk has a public `need` and a public `cap`. The easy offer takes numbers up to 3. The hard one takes a need up to 5 if the cap is 2 or more, and then some guards have to hold that know neither input. Every third desk has a third offer, for a need from 9 to 12.
So whether the hard guards can hold at all decides every answer, and one line of `desks.in` says it: a name, `yes`, `no` or `open`, where the guards come from, and the guards.

`desks.in` was written once by `python3 scripts/m189/measure.py draw DIR`, before the measurement:

- `trap`: 12 with step M175's trap and new numbers. `1 ≤ k · (a - 3b) ≤ 2` can't hold for `k` from 3 on.
- `drawn`: 24 by lot from step M182's 615 queries whose first search missed a division, as step M182A's record answers them.
- `long`: step M186's 20 slow ones. For some of them the first search uses up its steps."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
Row = tuple[tuple[int, ...], int]
Point = tuple[int, ...]
TABLE = "guardAtom, letFree, guardsClash, alternatives"
POINTS = ((8, 4), (8, 1), (4, 1), (13, 2))


def side(cs: tuple[int, ...], k: int) -> str:
    terms = [f"{c} * x{i}" for i, c in enumerate(cs) if c > 0]
    return " + ".join(terms + [str(max(k, 0))] * (k > 0 or not terms))


def guard(row: Row) -> str:
    """`cs · x + k ≤ 0`, with the negative parts on the right. The first coefficient is that of `x0`."""
    cs, k = row
    return f"atom!({side(cs, k)} ≤ {side(tuple(-c for c in cs), -k)})"


@dataclass(frozen=True)
class Desk:
    name: str
    group: str
    end: str
    source: str
    guards: str
    place: int

    @property
    def rows(self) -> list[Row]:
        return [(tuple(int(c) for c in cs.split(",")), int(k)) for text in self.guards.split(";") for cs, k in [text.split(":")]]

    @property
    def count(self) -> int:
        return 3 if self.place % 3 == 2 else 2

    @property
    def hard(self) -> int:
        """The place of the hard offer: first in every second desk, and last otherwise."""
        return 0 if self.place % 2 == 0 else self.count - 1

    def declared(self) -> str:
        n = max(len(cs) for cs, _ in self.rows)
        free = "; ".join(f"let {x} : N := free" for x in ("need", "cap", *(f"x{i}" for i in reversed(range(n)))))
        others = ["(atom!(need ≤ x0) &> atom!(x0 ≤ 3) &> x0)", "(atom!(9 ≤ need) &> atom!(need ≤ x0) &> atom!(x0 ≤ 12) &> x0)"][: self.count - 1]
        others.insert(self.hard, f"(atom!(need ≤ 5) &> atom!(2 ≤ cap) &> {' &> '.join([*map(guard, self.rows), 'x0'])})")
        body = others[-1]
        for w in reversed(others[:-1]):
            body = f"({w} <|> {body})"
        return f"@[logic] def {self.name} : N :=\n  {free}\n  {body}\n#logic_graph {self.name} public need cap\n#logic_neg_table {self.name} rules [{TABLE}]\n"

    def asked(self, p: Point) -> str:
        return f"({self.name}.replyAny (Request.any ({self.name}.input {p[0]} {p[1]})) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {self.name}.ctx {self.name}.L))"

    def ways(self, holds: bool) -> Callable[[Point], frozenset[int]]:
        """The offers with a result, if the hard guards can hold or not."""

        def at(p: Point) -> frozenset[int]:
            need, cap = p
            others = [need <= 3, 9 <= need <= 12][: self.count - 1]
            others.insert(self.hard, holds and need <= 5 and cap >= 2)
            return frozenset(i for i, h in enumerate(others) if h)

        return at

    def truths(self) -> list[Callable[[Point], frozenset[int]]]:
        """One, or both where nobody knows whether the hard guards can hold."""
        return [self.ways(h) for h in ({"yes": (True,), "no": (False,), "open": (True, False)}[self.end])]


def desks() -> list[Desk]:
    lines = [x.split("\t") for x in (HERE / "desks.in").read_text().splitlines()]
    return [Desk(name, group, end, source, guards, i) for i, (name, group, end, source, guards) in enumerate(lines)]
