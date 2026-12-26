#!/usr/bin/env python3
"""Step M60: the check of the runs of `m60`, and the counts.

    measure.py DIR

The requests are those of step M44 (`scripts/m44/measure.py cases DIR` writes them), and so are the columns and their order. What step M44 leaves is made again
here. Each derivation is worked out line by line by `scripts/m26/join.py`, on rows that are put together here. Each point that shows a condition to be needed is
put into the rows, and the hidden number is looked for. Where there is no answer, a search through the numbers below BOX looks for such a point.

The sets and the counts were fixed after a first look at the totals. No limit was changed because of a result."""
import importlib.util
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m44", HERE.parent / "m44/measure.py")
assert spec is not None and spec.loader is not None
m44 = importlib.util.module_from_spec(spec)
sys.modules["m44"] = m44
spec.loader.exec_module(m44)
from join import derived  # type: ignore[import-not-found]  # noqa: E402

Row = tuple[list[int], int]
Bounds = tuple[Row, Row]
BOX = 10


class Condition(NamedTuple):
    exact: str
    width: bool
    lower: bool
    upper: bool
    final: str
    found: bool

    @property
    def dropped(self) -> bool:
        return self.final not in ("needed", "stopped")


class Column(NamedTuple):
    rows: str
    before: int
    after: int
    conditions: list[Condition]

    @property
    def left(self) -> int:
        return sum(not c.dropped for c in self.conditions)


def minus(r: Row, k: int) -> Row:
    return [-c for c in r[0]], k - r[1]


def plus(r: Row, f: int, s: Row, k: int = 0) -> Row:
    return [a + f * b for a, b in zip(r[0], s[0], strict=True)], r[1] + f * s[1] + k


def needed(d: int, rows: list[Row], q: Bounds, y: tuple[int, ...]) -> bool:
    """The rows hold at y, and between the two bounds there is no multiple of d. The largest one under the upper bound would be one."""
    top = -m44.total(q[1], y) // d * d
    return all(m44.total(r, y) <= 0 for r in rows) and not m44.total(q[0], y) <= top


def condition(d: int, n: int, rows: list[Row], q: Bounds, fields: list[str]) -> Condition:
    lower, upper = q
    exact, width, low, high, final = fields
    gap = [([d, *minus(lower, 0)[0]], -lower[1] - (d - 1)), ([-d, *minus(upper, 1)[0]], 1 - upper[1]), *(([0, *cs], k) for cs, k in rows)]
    if exact[0] == "r":
        assert derived((n + 1, gap), exact[1:])
    elif exact[0] == "n":
        assert needed(d, rows, q, tuple(map(int, exact[1:].split(","))))
    if width != "-":
        assert derived((n, [minus(plus(lower, 1, upper, d - 1), 1), *rows]), width)
    up = [-(-c // d) for c in lower[0]], -(-lower[1] // d)
    down = [-c // d for c in upper[0]], -upper[1] // d
    for text, m in ((low, up), (high, down)):
        if text != "-":
            below, above = text.split("|")
            assert derived((n, [minus(plus(lower, -d, m), 1), *rows]), below) and derived((n, [minus(plus(upper, d, m), 1), *rows]), above)
    assert exact[0] != "n" or (width, low, high) == ("-", "-", "-")
    want = {"r": "gap", "n": "needed"}.get(exact[0], "width" if width != "-" else "multiple" if (low, high) != ("-", "-") else "stopped")
    assert final == want
    return Condition(exact, width != "-", low != "-", high != "-", final, final == "stopped" and any(needed(d, rows, q, y) for y in product(range(BOX), repeat=n)))


def cases(d: int, pairs: list[Bounds]) -> int:
    """Step M44's count: the unknowns whose remainder matters to a rounded lower bound."""
    return int(d ** len({j for q in pairs for j, c in enumerate(q[0][0]) if c % d}))


def column(guards: list[Row], i: int, line: list[str]) -> Column:
    d, qs = m44.needs(guards, i)
    pairs: list[Bounds] = [(q.lower, q.upper) for q in qs if isinstance(q, m44.Pair)]
    rows = [q for q in qs if not isinstance(q, m44.Pair)]
    n = len(guards[0][0]) - 1
    alone, fields = line[4], line[5:]
    assert int(line[2]) == d and len(fields) == 5 * len(pairs)
    if alone[0] == "r":
        assert derived((n, rows), alone[1:])
    elif alone[0] == "n":
        assert all(m44.total(r, tuple(map(int, alone[1:].split(",")))) <= 0 for r in rows)
    out = [condition(d, n, rows, q, fields[5 * j:5 * j + 5]) for j, q in enumerate(pairs)]
    left = [q for q, c in zip(pairs, out, strict=True) if not c.dropped]
    assert int(line[3]) == len(left)
    return Column(alone, cases(d, pairs), cases(d, left), out)


def spread(xs: list[int]) -> str:
    ys = sorted(xs)
    return f"median {ys[len(ys) // 2]}, 95% {ys[len(ys) * 95 // 100]}, most {ys[-1]}" if ys else "none"


def table(title: str, columns: list[Column]) -> None:
    cs = [c for x in columns for c in x.conditions]
    some = [x for x in columns if x.conditions]
    out = [c for c in cs if c.dropped]
    print(f"  {title}: {len(columns)} columns, {len(some)} with a condition; {len(cs)} conditions")
    print(f"    dropped {len(out)}, needed {sum(c.final == 'needed' for c in cs)}, no answer {sum(c.final == 'stopped' for c in cs)}, "
          f"of them needed by a search {sum(c.found for c in cs)}; reasons {dict(Counter(c.exact for c in cs if c.final == 'stopped'))}")
    print(f"    dropped by: exact {sum(c.exact[0] == 'r' for c in out)}, width {sum(c.width for c in out)}, a multiple {sum(c.lower or c.upper for c in out)}, "
          f"width or multiple {sum(c.width or c.lower or c.upper for c in out)}; not by the exact test {sum(c.exact[0] != 'r' for c in out)}")
    print(f"    columns: rows only now {sum(x.left == 0 for x in some)}, fewer conditions {sum(0 < x.left < len(x.conditions) for x in some)}, as before "
          f"{sum(x.left == len(x.conditions) for x in some)}")
    print(f"    remainder cases before: {spread([x.before for x in some])}; after: {spread([x.after for x in some])}")


def main() -> None:
    out = Path(sys.argv[1])
    replies = 0
    for name, rs in m44.requests().items():
        lines = iter((out / f"{name}.out").read_text().splitlines())
        taken: dict[str, list[Column]] = {}
        for r in rs:
            for i in range(1, r.unknowns):
                line = next(lines).split("\t")
                assert line[:2] == [r.name, str(i)]
                taken.setdefault(r.name, []).append(column(r.guards, i, line))
        assert next(lines, None) is None
        columns = [x for xs in taken.values() for x in xs]
        replies += sum(len(x.conditions) for x in columns)
        print(f"{name}: {len(rs)} systems")
        for word, kind in (("the rows left have a solution", "n"), ("they have none", "r"), ("not known", "s")):
            table(word, [x for x in columns if x.rows[0] == kind])
        if name == "known":
            of = {n: taken[n] for n, (_, kinds) in m44.known().items() if "unbounded" in kinds}
            print(f"  unbounded requests: {len(of)}; with a column that leaves only rows, before {sum(any(not x.conditions for x in xs) for xs in of.values())}, "
                  f"now {sum(any(x.left == 0 for x in xs) for xs in of.values())}")
            print(f"  such columns, before {sum(not x.conditions for xs in of.values() for x in xs)}, now {sum(x.left == 0 for xs in of.values() for x in xs)} "
                  f"of {sum(map(len, of.values()))}")
    print(f"{replies} conditions agree")


if __name__ == "__main__":
    main()
