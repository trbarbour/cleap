"""Step M186: queries with `k` alternatives of which some are slow. An easy one asks for a number from `need` to 5.

`slow.in` has the slow ones, which are requests of step M182 (seed 1821) with unusually long searches: a name, how the search ends (`yes`, `no` or `open`), the request's name there, and its guards."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
LINES = [x.split("\t") for x in (HERE / "slow.in").read_text().splitlines()]
GUARDS = {name: guards for name, _, _, guards in LINES}
ENDS = {name: end for name, end, _, _ in LINES}
TABLE = "guardAtom, letFree, guardsClash, alternatives"
Row = tuple[tuple[int, ...], int]


def rows(slow: str) -> list[Row]:
    """In a row the first coefficient is that of the result."""
    return [(tuple(int(c) for c in cs.split(",")), int(k)) for text in GUARDS[slow].split(";") for cs, k in [text.split(":")]]


def side(cs: tuple[int, ...], k: int) -> str:
    terms = [f"{c} * x{i}" for i, c in enumerate(cs) if c > 0]
    return " + ".join(terms + [str(max(k, 0))] * (k > 0 or not terms))


def alternative(slow: str) -> str:
    return " &> ".join([*(f"atom!({side(cs, k)} ≤ {side(tuple(-c for c in cs), -k)})" for cs, k in rows(slow)), "x0"])


@dataclass(frozen=True)
class Query:
    """`places` are those of the slow alternatives, counted from 0."""

    slow: str
    ways: int
    places: tuple[int, ...]

    @property
    def name(self) -> str:
        return f"{self.slow}_{self.ways}_{''.join(map(str, self.places))}"

    def declared(self) -> str:
        n = max(len(cs) for cs, _ in rows(self.slow))
        free = "; ".join(f"let {x} : N := free" for x in ("need", *(f"x{i}" for i in reversed(range(n)))))
        easy = "atom!(need ≤ x0) &> atom!(x0 ≤ 5) &> x0"
        ways = [f"({alternative(self.slow) if i in self.places else easy})" for i in range(self.ways)]
        body = ways[-1]
        for w in reversed(ways[:-1]):
            body = f"({w} <|> {body})"
        q = self.name
        return f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q} public need\n#logic_neg_table {q} rules [{TABLE}]\n"

    def asked(self, need: int) -> str:
        return asked(self.name, need)

    def right(self, need: int) -> str:
        """The answer, as far as the search of the slow alternative alone tells it. An easy alternative has a result where `need` is at most 5."""
        if need <= 5 and len(self.places) < self.ways:
            return "yes"
        return ENDS[self.slow]


def asked(q: str, need: int) -> str:
    return f"({q}.replyAny (Request.any ({q}.input {need})) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"
