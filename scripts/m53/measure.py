#!/usr/bin/env python3
"""Step M53: the requests of the measurement, and the check of the runs of `m53`.

    measure.py cases DIR             writes DIR/*.in
    measure.py check DIR LIMIT SIDE  computes each reply of DIR/*.out again and prints the counts

The requests are those of step M44 (`scripts/m44/measure.py`): the 58 systems of step M25, and two sets of 2,000 made ones, with coefficients up to 3 and up
to 9. Every order of the hidden unknowns is run. These counts were fixed before the first run; the kinds of values that are left, and the links with bounds from
both sides, were added after it:

  first     some order has a first link that leaves only rows
  complete  all hidden unknowns are out, and only rows are left
  last      all are out, and the last one left a condition on remainders
  short     the chain ended while hidden unknowns were still there

Each chain is computed again here, with its last rows and the points put back. Each of these points is tried on the original guards. Where the reply has no
point, a search through the hidden numbers up to BOX finds none either."""
import importlib.util
import sys
from collections.abc import Callable
from itertools import permutations, product
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m44", HERE.parent / "m44/measure.py")
assert spec and spec.loader
m44 = importlib.util.module_from_spec(spec)
sys.modules["m44"] = m44
spec.loader.exec_module(m44)

Row = tuple[list[int], int]
Point = tuple[int, ...]
BOX = 7


class Reply(NamedTuple):
    order: Point
    end: str
    taken: int
    magnitudes: list[int]
    counts: list[int]
    size: int
    both: int
    left: str

    @property
    def kind(self) -> str:
        if self.end == "residual":
            return "last" if self.taken == len(self.order) else "short"
        return self.end


def least(rows: list[Row], i: int, y: Point) -> int:
    """The least number for the place `i` with the others `y`: the largest lower bound, rounded up."""
    low = [(-cs[i], m44.total((cs[:i] + cs[i + 1:], k), y)) for cs, k in rows if cs[i] < 0]
    return int(max([0, *(-(-v // c) for c, v in low)]))


def ups(d: int, q: object, y: Point) -> bool:
    """Whether a need holds: a row, or a multiple of `d` between two bounds."""
    if isinstance(q, m44.Pair):
        return bool(-(-m44.total(q.lower, y) // d) * d + m44.total(q.upper, y) <= 0)
    return bool(m44.total(q, y) <= 0)


def values(rows: list[Row]) -> str:
    """What the last rows say of the first unknown, where it is the only one."""
    if any(k > 0 for cs, k in rows if cs[0] == 0):
        return "none"
    low = max([0, *(-(-k // -cs[0]) for cs, k in rows if cs[0] < 0)])
    high = min((-k // cs[0] for cs, k in rows if cs[0] > 0), default=None)
    if high is not None:
        return "none" if high < low else "a range"
    return "from some number on" if low else "every number"


def show(q: object) -> str:
    return f"p{m44.show(q.lower)}|{m44.show(q.upper)}" if isinstance(q, m44.Pair) else f"r{m44.show(q)}"


def check(guards: list[Row], n: int, order: Point, line: list[str], limit: int, side: int) -> Reply:
    rows, names, links = guards, list(range(n)), []
    end, d, left = "complete", 1, []
    magnitudes, counts, both = [], [], 0
    for x in order:
        i = names.index(x)
        low, up = (sum(s * cs[i] > 0 for cs, _ in rows) for s in (-1, 1))
        needed = len(rows) - low + low * up
        if needed > limit:
            end = f"wide:{needed}"
            break
        d, left = m44.needs(rows, i)
        links.append((rows, i))
        names.remove(x)
        if any(isinstance(q, m44.Pair) for q in left):
            end = "residual"
            break
        rows = left
        magnitudes.append(d)
        counts.append(len(rows))
        both += low > 0 < up
    out = left if end == "residual" else rows
    text = ";".join([*([str(d)] if end == "residual" else []), *map(show, out)])
    found = []
    taken = n - len(names)
    for y in product(range(side), repeat=len(names)):
        if not all(ups(d, q, y) for q in out):
            found.append("-")
            gone = [x for x in range(n) if x not in names]
            for t in product(range(BOX), repeat=taken):
                at = dict(zip(names, y, strict=True)) | dict(zip(gone, t, strict=True))
                assert not all(m44.total(r, tuple(at[x] for x in range(n))) <= 0 for r in guards), (order, at)
            continue
        z: Point = y
        for before, i in reversed(links):
            z = (*z[:i], least(before, i, z), *z[i:])
        assert all(m44.total(r, z) <= 0 for r in guards), (order, z)
        assert tuple(z[x] for x in names) == y
        found.append(",".join(map(str, z)))
    expected = [end, ",".join(map(str, order[:taken])), ",".join(map(str, magnitudes)), ",".join(map(str, counts)), text, ";".join(found)]
    assert line == expected, (order, line, expected)
    size = max(m44.size([r]) for q in (out or [([0], 0)]) for r in ([q.lower, q.upper] if isinstance(q, m44.Pair) else [q]))
    return Reply(order, end, taken, magnitudes, counts, size, both, values(rows) if end == "complete" else "")


def show_set(title: str, sets: list[list[Reply]]) -> None:
    """The counts for some systems, each with all its orders. The written order is the first one."""
    if not sets:
        return

    def some(p: Callable[[Reply], bool]) -> str:
        return f"{sum(any(map(p, rs)) for rs in sets)} (written order {sum(p(rs[0]) for rs in sets)}, all orders {sum(all(map(p, rs)) for rs in sets)})"

    print(f"  {title}: {len(sets)} systems, {sum(map(len, sets))} orders")
    print(f"    a first link that leaves only rows: {some(lambda r: bool(r.magnitudes))}")
    print(f"    complete: {some(lambda r: r.kind == 'complete')}, with units only: {some(lambda r: r.kind == 'complete' and set(r.magnitudes) <= {1})}")
    print(f"    all out: {some(lambda r: r.kind in ('complete', 'last'))}")
    hidden = [len(rs[0].order) for rs in sets]
    print(f"    hidden unknowns: {sorted((h, hidden.count(h)) for h in set(hidden))}")
    print(f"    short in every order, by (hidden, most taken out): "
          f"{ {k: v for k, v in sorted(tally([(h, max(r.taken for r in rs)) for h, rs in zip(hidden, sets, strict=True) if all(r.kind == 'short' for r in rs)]).items())} }")
    print(f"    ends of the orders: {tally([r.kind.split(':')[0] for rs in sets for r in rs])}")
    for rs in sets:
        assert len({r.left for r in rs if r.left}) <= 1
    print(f"    values left, by system: {tally([next(r.left for r in rs if r.left) for rs in sets if any(r.left for r in rs)])}")
    done = [r for rs in sets for r in rs if r.kind == "complete"]
    if done:
        print(f"    complete orders: links {m44.spread([len(r.magnitudes) for r in done])}; largest magnitude {m44.spread([max(r.magnitudes, default=1) for r in done])}; "
              f"of these links, {sum(r.both for r in done)} of {sum(len(r.magnitudes) for r in done)} with bounds from both sides; rows at most {m44.spread([max(r.counts, default=0) for r in done])}; largest number at the end {m44.spread([r.size for r in done])}")


def tally[T](xs: list[T]) -> dict[T, int]:
    return {x: xs.count(x) for x in dict.fromkeys(xs)}


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in m44.requests().items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    limit, side = int(sys.argv[3]), int(sys.argv[4])
    replies = 0
    for name, rs in m44.requests().items():
        lines = iter((out / f"{name}.out").read_text().splitlines())
        all_: dict[str, list[Reply]] = {}
        for r in rs:
            all_[r.name] = []
            for order in permutations(range(1, r.unknowns)):
                head, shown, *line = next(lines).split("\t")
                assert (head, shown) == (r.name, ",".join(map(str, order)))
                all_[r.name].append(check(r.guards, r.unknowns, order, line, limit, side))
        assert next(lines, None) is None
        replies += sum(map(len, all_.values()))
        print(f"{name}:")
        if name != "known":
            show_set("made", list(all_.values()))
            continue
        requests = [(r, kind) for r, kinds in m44.known().values() for kind in kinds]
        unbounded = [r for r, kind in requests if kind == "unbounded"]
        mixed = [r for r in unbounded if all(len({abs(cs[i]) for cs, _ in r.guards} - {0}) > 1 for i in range(1, r.unknowns))]
        show_set("unbounded requests", [all_[r.name] for r in unbounded])
        show_set("of these, no column of one magnitude", [all_[r.name] for r in mixed])
        print(f"  the {len(mixed)} are {len({r.name for r in mixed})} systems, {sum(any(x.kind == 'complete' for x in all_[k]) for k in {r.name for r in mixed})} complete")
        show_set("the others", [all_[r.name] for r in unbounded if r not in mixed])
        for r in dict.fromkeys(r.name for r in mixed):
            print(f"    {r}: {'; '.join(map(brief, all_[r]))}")
    print(f"{replies} replies agree")


def brief(r: Reply) -> str:
    return f"{','.join(map(str, r.order))} {r.kind} {r.taken} {r.magnitudes}"


if __name__ == "__main__":
    main()
