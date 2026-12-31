"""Step M197: step M193's requests, and new ones where a result is found by an expensive alternative.

The guards are those of step M186's `slow.in`. An easy alternative asks for a number from `need` to 5, so at 6 it has none. An unread one has a `match` as its result; at 6 it has a result only in the group `table`."""

from __future__ import annotations

import importlib.util
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
NEED = 6
YES = ("yes", *(f"held{i}" for i in range(6)))
NO = ("no", *(f"held{i}" for i in range(6, 12)))
EASY, UNREAD, WITH = "easy", "unread", "unreadWith"


def step193() -> Any:
    mine = sys.modules.pop("queries", None)
    spec = importlib.util.spec_from_file_location("queries", HERE.parent / "m193" / "queries.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["queries"] = module
    spec.loader.exec_module(module)
    del sys.modules["queries"]
    if mine:
        sys.modules["queries"] = mine
    return module


M193 = step193()
M186 = M193.step186()["queries"]


@dataclass(frozen=True)
class Request:
    key: str
    group: str
    q: str
    declared: str
    asked: str
    right: str


@dataclass(frozen=True)
class Query:
    group: str
    ways: tuple[str, ...]
    """A name of guards, or `EASY`, `UNREAD` or `WITH`."""

    @property
    def name(self) -> str:
        return f"{self.group}_" + "_".join(self.ways)

    def declared(self) -> str:
        n = max(len(cs) for w in self.ways if w in M186.GUARDS for cs, _ in M186.rows(w))
        free = "; ".join(f"let {x} : N := free" for x in ("need", *(f"x{i}" for i in reversed(range(n)))))
        shapes = {EASY: "atom!(need ≤ x0) &> atom!(x0 ≤ 5) &> x0"} | {u: f"atom!(need ≤ x0) &> atom!(x0 ≤ {top}) &> (match x0 with | .zero => N.succ .zero | .succ w => w)" for u, top in ((UNREAD, 5), (WITH, 9))}
        ways = [f"({shapes[w] if w in shapes else M186.alternative(w)})" for w in self.ways]
        body = ways[-1]
        for w in reversed(ways[:-1]):
            body = f"({w} <|> {body})"
        q = self.name
        return f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q} public need\n#logic_neg_table {q} rules [{M186.TABLE}]\n"

    @property
    def right(self) -> str:
        ends = [{EASY: "no", UNREAD: "no", WITH: "yes"}.get(w) or M186.ENDS[w] for w in self.ways]
        return "yes" if "yes" in ends else "open" if "open" in ends else "no"

    def request(self, value: int | None = None) -> Request:
        q = self.name
        what = f"Request.any ({q}.input {NEED})" if value is None else f"Request.value ({q}.input {NEED}) (.ofNat {value})"
        asked = f"({q}.reply{'Any' if value is None else ''} ({what}) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"
        return Request(f"{q}({NEED})" + ("" if value is None else f"={value}"), self.group, q, self.declared(), asked, self.right)


def old() -> list[Request]:
    return [Request(r.key, r.group, r.q, r.declared, r.asked, r.right) for r in M193.requests()]


def values() -> list[Query]:
    return [Query("value", (EASY, y, EASY, EASY)) for y in YES]


def new() -> list[Request]:
    out = []
    # The one with the result at the first, a middle and the last place.
    out += [Query("place", (EASY,) * p + (y,) + (EASY,) * (3 - p)) for y in YES[1:] for p in (0, 2, 3)]
    # Beside one that isn't read, and that has no result either.
    out += [Query("unread", ways) for y in YES for ways in ((UNREAD, y, EASY), (y, EASY, UNREAD))]
    # After an expensive one without a result, and before it; and two expensive ones with a result.
    out += [Query("two", ways) for y, n in zip(YES, NO, strict=True) for ways in ((n, y, EASY), (EASY, y, n))]
    out += [Query("two", (a, b)) for a, b in zip(YES, YES[1:])]
    # Only the table can find the result; and it could, but an expensive alternative has one too.
    out += [Query("table", (n, EASY, WITH)) for n in NO]
    out += [Query("both", (y, EASY, WITH)) for y in YES]
    requests = [q.request() for q in out]
    # One value is asked for: the one that the command finds without a limit (`values.in`, written before the run).
    found = dict(x.split("\t") for x in (HERE / "values.in").read_text().splitlines())
    requests += [q.request(int(found[q.name])) for q in values() if q.name in found]
    assert len({r.key for r in requests}) == len(requests)
    return requests


def requests() -> list[Request]:
    return old() + new()
