#!/usr/bin/env python3
"""Step M59: the check of the runs of `m59`, and the counts.

    measure.py DIR RUN SET ROWS LINKS     checks each reply of DIR/RUN.out, about the requests of SET, and prints the counts

The requests are those of step M43 (`scripts/m43/measure.py cases DIR` writes them). The three searches are done again here, with the rows of step M35's second
program and with a dictionary for the memory. The answer, the links, the entries and their rows must agree, and an order that is found is run again. For the sets
of step M35 every permutation is run too. The sets and limits were fixed before the final program, which I made faster twice after a look at its times."""
import importlib.util
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m43", HERE.parent / "m43/measure.py")
assert spec is not None and spec.loader is not None
m43 = importlib.util.module_from_spec(spec)
sys.modules["m43"] = m43
spec.loader.exec_module(m43)

Row = tuple[list[int], int]
KINDS = ("plain", "asIs", "anyOrder")
ROOM = 100000
LEAST = 2


class Search:
    """The full search that takes the fewest rows first. What failed is kept with the unknowns and the rows, which are sorted for `anyOrder`."""

    def __init__(self, kind: str, limit: int, links: int) -> None:
        self.kind, self.limit, self.left, self.room = kind, limit, links, ROOM
        self.failed: dict[object, int] = {}
        self.asked = self.hits = 0

    def key(self, names: list[int], hidden: list[int], rows: list[Row]) -> object:
        frozen = [(tuple(cs), k) for cs, k in rows]
        return tuple(names), tuple(hidden), tuple(sorted(frozen) if self.kind == "anyOrder" else frozen)

    def go(self, names: list[int], hidden: list[int], rows: list[Row]) -> list[int] | str:
        if not hidden:
            return []
        remember = self.kind != "plain" and len(hidden) >= LEAST
        key = self.key(names, hidden, rows) if remember else None
        self.asked += remember
        if remember and key in self.failed:
            self.hits += 1
            return "exhausted"
        can: list[tuple[int, list[Row]]] = []
        for x in hidden:
            new = m43.project(rows, names.index(x))
            if not isinstance(new, tuple) and len(new) <= self.limit:
                can.append((x, new))
        for x, new in sorted(can, key=lambda c: len(c[1])):
            if self.left == 0:
                return "links"
            self.left -= 1
            end = self.go([y for y in names if y != x], [y for y in hidden if y != x], new)
            if end == "links":
                return end
            if isinstance(end, list):
                return [x, *end]
        if remember and len(rows) <= self.room:
            self.failed[key] = len(rows)
            self.room -= len(rows)
        return "exhausted"


class Seen(NamedTuple):
    reply: str
    links: int
    asked: int
    hits: int
    entries: int
    rows: int
    time: int


def check(r: Any, kind: str, line: list[str], limit: int, links: int) -> Seen:
    s = Search(kind, limit, links)
    end = s.go(list(range(r.unknowns)), list(range(1, r.unknowns)), r.guards)
    said = end if isinstance(end, str) else ",".join(map(str, end))
    assert line[:6] == [r.name, kind, said, str(links - s.left), str(len(s.failed)), str(sum(s.failed.values()))], (line, said, links - s.left)
    if isinstance(end, list):
        assert m43.again(r, tuple(end), limit).rows is not None, r.name
    return Seen(end if isinstance(end, str) else "order", links - s.left, s.asked, s.hits, len(s.failed), sum(s.failed.values()), int(line[6]))


def spread(xs: list[int]) -> str:
    ys = sorted(xs)
    return f"median {ys[len(ys) // 2]}, 99% {ys[len(ys) * 99 // 100]}, most {ys[-1]}, sum {sum(ys)}"


def main() -> None:
    out, name, chosen, limit, links = Path(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    rs = m43.sets()[chosen]
    lines = [line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()]
    assert len(lines) == 3 * len(rs)
    seen = [[check(r, kind, lines[3 * j + i], limit, links) for i, kind in enumerate(KINDS)] for j, r in enumerate(rs)]
    for r, (plain, *others) in zip(rs, seen, strict=True):
        assert all(plain.reply == "links" or (s.reply == plain.reply and s.links <= plain.links) for s in others), r.name
    if chosen != "large":
        for r, xs in zip(rs, seen, strict=True):
            ends = any(m43.again(r, order, limit).rows is not None for order in permutations(range(1, r.unknowns)))
            assert all(s.reply == ("order" if ends else "exhausted") for s in xs), r.name
    print(f"\n== {name}: {len(rs)} requests, at most {links} links")
    for i, kind in enumerate(KINDS):
        mine = [xs[i] for xs in seen]
        print(f"  {kind}: {dict(Counter(s.reply for s in mine))}; links {spread([s.links for s in mine])}")
        print(f"    time, ns: {spread([s.time for s in mine])}")
        if kind != "plain":
            print(f"    asked {sum(s.asked for s in mine)}, hits {sum(s.hits for s in mine)}, in {sum(s.hits > 0 for s in mine)} requests; "
                  f"entries {spread([s.entries for s in mine])}; their rows {spread([s.rows for s in mine])}")
            pairs = [(xs[0], xs[i]) for xs in seen]
            print(f"    faster than plain in {sum(b.time < a.time for a, b in pairs)}, slower in {sum(b.time > a.time for a, b in pairs)}")
            for title, some in (("with a hit", [p for p in pairs if p[1].hits]), ("without", [p for p in pairs if not p[1].hits])):
                if some:
                    print(f"    {title}: {len(some)}, time {sum(a.time for a, _ in some)} and {sum(b.time for _, b in some)}, "
                          f"links {sum(a.links for a, _ in some)} and {sum(b.links for _, b in some)}")
    print(f"{len(lines)} replies agree")


if __name__ == "__main__":
    main()
