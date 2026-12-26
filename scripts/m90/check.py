#!/usr/bin/env python3
"""Step M90: the requests, the check of the runs, and the tables (PROTOCOL.md).

    check.py cases DIR    writes DIR/*.in
    check.py show DIR     checks DIR/*.replies and DIR/*.visits and prints the tables, with DIR/*.times"""
import importlib.util
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m62cases", HERE.parent / "m62" / "cases.py")
assert spec and spec.loader
m62: Any = importlib.util.module_from_spec(spec)
sys.modules["m62cases"] = m62
spec.loader.exec_module(m62)

type Row = tuple[list[int], int]
type Request = tuple[str, int, list[Row]]
SETS = ("base", "steep", "sparse", "equation", "held")
WAYS = ("library", "once", "early")
SIDES = [2**i - 1 for i in range(17)]


def requests() -> dict[str, list[Request]]:
    old = m62.unseen()
    return {k: old[k] for k in SETS[:-1]} | {"held": m62.drawn("Ha", 9001, 2000, 40) + m62.drawn("Hb", 9002, 2000, 400, 9)}


def low(side: int, cs: list[int]) -> int:
    return sum(c * side for c in cs if c < 0)


class Search:
    """The boxes again, with the rows that each way reads. The search is written from its description: the ends come from one look at each row."""

    def __init__(self, work: int) -> None:
        self.left, self.nodes, self.shut, self.rows, self.early = work, 0, 0, 0, 0

    def box(self, side: int, n: int, rows: list[Row]) -> list[int] | None | bool:
        """Numbers, or None if there are none, or False if the work ran out."""
        if n == 0:
            return [] if all(k <= 0 for _, k in rows) else None
        self.nodes += 1
        self.rows += len(rows)
        lo, hi, reading = 0, side + 1, True
        for (d, *ds), k in rows:
            reading = reading and lo < hi
            self.early += reading
            s = k + low(side, ds)
            if d > 0:
                hi = min(hi, max(-s // d + 1, 0))
            elif d < 0:
                lo = max(lo, -(s // d) if s > 0 else 0)
            elif s > 0:
                hi = 0
        self.shut += hi <= lo
        for x in range(lo, hi):
            if self.left == 0:
                return False
            self.left -= 1
            y = self.box(side, n - 1, [(cs[1:], cs[0] * x + k) for cs, k in rows])
            if y is False:
                return False
            if y is not None:
                assert isinstance(y, list)
                return [x, *y]
        return None


def again(r: Request) -> tuple[str, int, Search]:
    s = Search(2000)
    for side in SIDES:
        y = s.box(side, r[1], r[2])
        if y is False:
            return "spent", 2000, s
        if y is not None:
            assert isinstance(y, list)
            return ",".join(map(str, y)), 2000 - s.left, s
    return "ended", 2000 - s.left, s


class Line(NamedTuple):
    reply: str
    tried: int
    steps: int
    objects: int


def show(out: Path) -> None:
    totals: dict[tuple[str, str], list[float]] = defaultdict(lambda: [0.0, 0.0])
    for name, rs in requests().items():
        by_name = {r[0]: r for r in rs}
        lines: dict[tuple[str, str], dict[str, Line]] = defaultdict(dict)
        for text in (out / f"{name}.replies").read_text().splitlines():
            request, program, way, words, *work = text.split("\t")
            lines[request, program][way] = Line(words, *map(int, work))
        sums = [0] * 6
        kinds: dict[str, int] = defaultdict(int)
        for text in (out / f"{name}.visits").read_text().splitlines():
            request, *numbers = text.split("\t")
            m, nodes, shut, library, once, early = map(int, numbers)
            reply, tried, s = again(by_name[request])
            said = lines[request, "boxes"]["library"]
            assert reply == said.reply and tried == said.tried, request
            assert (nodes, shut, library, once, early) == (s.nodes, s.shut, 2 * s.rows, s.rows, s.early), (request, nodes, shut, once, early, vars(s))
            sums = [a + b for a, b in zip(sums, (m, nodes, shut, library, once, early), strict=True)]
            kinds[reply if reply in ("ended", "spent") else "numbers"] += 1
        for (request, program), ways in lines.items():
            assert len({w[:3] for w in ways.values()}) == 1, (request, program)
            words = ways["library"].reply
            if words not in ("ended", "spent"):
                point = list(map(int, words.split(",")))
                assert all(sum(c * x for c, x in zip(cs, point, strict=True)) + k <= 0 for cs, k in by_name[request][2]), request
        print(f"{name}: {sum(kinds.values())} open requests; the boxes alone: {dict(kinds)}")
        print(f"  nodes {sums[1]}, without a number {sums[2]}; rows read: library {sums[3]}, once {sums[4]}, early {sums[5]}")
        spent: dict[str, list[list[float]]] = defaultdict(list)
        for text in (out / f"{name}.times").read_text().splitlines():
            _, program, *ns = text.split("\t")
            spent[program].append([int(x) / 1e6 for x in ns])
        for program, each in spent.items():
            objects = [sum(ways[w].objects for (_, p), ways in lines.items() if p == program) for w in WAYS]
            print(f"  {program}: objects " + ", ".join(f"{w} {x}" for w, x in zip(WAYS, objects, strict=True))
                  + "; ms " + ", ".join(f"{w} {sum(t[i] for t in each):.1f}" for i, w in enumerate(WAYS)))
            for i in (1, 2):
                more = [t[i] - t[0] for t in each]
                print(f"    {WAYS[i]}: slower in {sum(d > 0 for d in more)} of {len(more)}, by more than 5% in {sum(t[i] > 1.05 * t[0] for t in each)}, by at most {max(more):.3f} ms; "
                      f"slower ones together {sum(d for d in more if d > 0):.1f} ms, faster ones {-sum(d for d in more if d < 0):.1f} ms")
            for i, w in enumerate(WAYS):
                totals[program, w][0] += objects[i]
                totals[program, w][1] += sum(t[i] for t in each)
    for (program, w), (objects_, ms) in totals.items():
        print(f"all, {program}, {w}: {objects_:.0f} objects, {ms:.1f} ms")


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(m62.m34.Request(*r).line() for r in rs))
    else:
        show(out)


if __name__ == "__main__":
    main()
