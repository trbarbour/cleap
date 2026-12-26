#!/usr/bin/env python3
"""Step M43: the requests of the measurement, and the check of the runs of `m43`.

    measure.py cases DIR                  writes DIR/*.in
    measure.py check DIR SET ROWS LINKS   computes each reply of DIR/SET.out again and prints the counts

  known, fresh, unit, sparse, difference  the sets of step M35 (`scripts/m35/cases.py`), unchanged
  large  100 systems with 8 or 9 unknowns and 9 to 13 guards, each with two or three coefficients of 1 or -1 (S)

The seeds, shapes and limits were fixed before the first run. For the sets of step M35 every permutation is run too, with that step's own second program."""
import sys
from collections import Counter
from collections.abc import Iterator
from itertools import permutations
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m35")]
# `summary` comes first: with `cases` the folder of step M26 is searched before, and it has a `summary` too.
from summary import Run, again, holds, interval, project, spread  # noqa: E402
from cases import Request, Row, known, requests  # noqa: E402
from check import draws  # noqa: E402

KINDS = [("one", "inOrder"), ("one", "fewest"), ("all", "inOrder"), ("all", "fewest")]


def large() -> Iterator[Request]:
    raw = draws(43)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(100):
        n, m = rnd(8, 9), rnd(9, 13)
        guards: list[Row] = []
        for _ in range(m):
            free, cs = list(range(n)), [0] * n
            for _ in range(rnd(2, 3)):
                cs[free.pop(rnd(0, len(free) - 1))] = 2 * rnd(0, 1) - 1
            guards.append((cs, rnd(-3, 3)))
        yield Request(f"S:{i}", n, guards)


def sets() -> dict[str, list[Request]]:
    return {**requests(), "large": list(large())}


class Dead(NamedTuple):
    unsupported: int
    wide: int


class Search:
    """The search again, with the rows of step M35's second program."""

    def __init__(self, reach: str, policy: str, limit: int, links: int) -> None:
        self.reach, self.policy, self.limit, self.left = reach, policy, limit, links

    def go(self, names: list[int], hidden: list[int], rows: list[Row]) -> list[int] | Dead | None:
        if not hidden:
            return []
        unsupported = wide = 0
        can: list[tuple[int, list[Row]]] = []
        for x in hidden:
            new = project(rows, names.index(x))
            if isinstance(new, tuple):
                unsupported += 1
            elif len(new) > self.limit:
                wide += 1
            else:
                can.append((x, new))
        if self.policy == "fewest":
            can.sort(key=lambda c: len(c[1]))
        for x, new in can[:1] if self.reach == "one" else can:
            if self.left == 0:
                return None
            self.left -= 1
            end = self.go([y for y in names if y != x], [y for y in hidden if y != x], new)
            if end is None:
                return None
            if isinstance(end, list):
                return [x, *end]
            unsupported, wide = unsupported + end.unsupported, wide + end.wide
        return Dead(unsupported, wide)


class Seen(NamedTuple):
    reply: str
    tried: int
    peak: int
    wide: bool


def check(r: Request, line: list[str], limit: int, links: int) -> tuple[Seen, Run | None]:
    s = Search(line[1], line[2], limit, links)
    end = s.go(list(range(r.unknowns)), list(range(1, r.unknowns)), r.guards)
    assert int(line[3]) == links - s.left, line
    if end is None:
        assert line[4:] == ["links"], line
        return Seen("links", int(line[3]), 0, False), None
    if isinstance(end, Dead):
        assert line[4:] == ["exhausted", str(end.unsupported), str(end.wide)], line
        return Seen("exhausted", int(line[3]), 0, end.wide > 0), None
    run = again(r, tuple(end), limit)
    assert line[4:] == ["order", ",".join(map(str, end)), *run.reply[1:]], line
    if run.reply[3] != "-":
        assert holds(r.guards, [int(t) for t in run.reply[3].split(",")]), line
    return Seen("order", int(line[3]), max(run.counts), False), run


def show(title: str, rs: list[Request], seen: dict[str, list[Seen]], every: dict[str, list[int]] | None, given: dict[str, bool]) -> None:
    """`every` has the peaks of all permutations that end, `given` whether the order in which the unknowns are written ends."""
    print(f"\n== {title}: {len(rs)} requests; the written order ends in {sum(given[r.name] for r in rs)}" +
          ("" if every is None else f", some order in {sum(bool(every[r.name]) for r in rs)}"))
    for i, (reach, policy) in enumerate(KINDS):
        mine = [(r, seen[r.name][i]) for r in rs]
        ends = [(r, s) for r, s in mine if s.reply == "order"]
        print(f"  {reach} {policy}: {dict(Counter(s.reply for _, s in mine))}, dead ends with a refusal for rows {sum(s.wide for _, s in mine)}")
        if ends:
            print(f"    most rows: {spread([s.peak for _, s in ends])}; links: {spread([s.tried for _, s in ends])}")
        if every is not None and ends:
            best = [s.peak - min(every[r.name]) for r, s in ends]
            print(f"    rows above the best order: none {best.count(0)}, {spread(best)}; as many as in the worst of several {sum(s.peak == max(every[r.name]) > min(every[r.name]) for r, s in ends)}")
        dead = [s.tried for _, s in mine if s.reply == "exhausted"]
        if dead:
            print(f"    links to find that there is none: {spread(dead)}")
    both = [r for r in rs if all(seen[r.name][i].reply == "order" for i in (2, 3))]
    if both:
        a, b = ([seen[r.name][i].peak for r in both] for i in (2, 3))
        print(f"  all, both policies end in {len(both)}: fewest has less rows in {sum(y < x for x, y in zip(a, b, strict=True))}, more in {sum(y > x for x, y in zip(a, b, strict=True))}; "
              f"median {median(a):g} and {median(b):g}, sum {sum(a)} and {sum(b)}")


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in sets().items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    name, limit, links = sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    rs = sets()[name]
    lines = [line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()]
    assert [tuple(line[:3]) for line in lines] == [(r.name, *k) for r in rs for k in KINDS]
    seen: dict[str, list[Seen]] = {}
    every: dict[str, list[int]] | None = None if name == "large" else {}
    given: dict[str, bool] = {}
    for j, r in enumerate(rs):
        pairs = [check(r, line, limit, links) for line in lines[4 * j:4 * j + 4]]
        seen[r.name] = [s for s, _ in pairs]
        ended = [run.rows for _, run in pairs if run is not None and run.rows is not None]
        given[r.name] = again(r, tuple(range(1, r.unknowns)), limit).rows is not None
        assert all(interval(rows) == interval(ended[0]) for rows in ended), r.name
        if every is None:
            continue
        runs = [again(r, order, limit) for order in permutations(range(1, r.unknowns))]
        every[r.name] = [max(run.counts) for run in runs if run.rows is not None]
        assert all(interval(run.rows) == interval(ended[0]) for run in runs if run.rows is not None), r.name
        for s in seen[r.name][2:]:
            assert s.reply == ("order" if every[r.name] else "exhausted"), r.name
    if name != "known":
        show(name, rs, seen, every, given)
        return
    by_name = {r.name: r for r in rs}
    for kind in ("unbounded", "box"):
        show(f"known, {kind}", [by_name[h.request.name] for h in known() if h.kind == kind], seen, every, given)
        for h in known():
            if h.kind == kind and seen[h.request.name][2].reply == "order":
                print(f"  {h.request.name}: written order {'ends' if given[h.request.name] else 'refused'}; " + ", ".join(f"{a} {b} {s.reply}" for (a, b), s in zip(KINDS, seen[h.request.name], strict=True)))


if __name__ == "__main__":
    main()
