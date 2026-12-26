#!/usr/bin/env python3
"""Step M55: the check of the runs of `m55`, and the counts.

    measure.py DIR CASES

The requests are those of step M45 (`scripts/m45/measure.py cases DIR` writes them). The loose rows are made again here, each derivation is worked out line by
line by `scripts/m26/join.py`, and each point is put into the original guards. The evidence of step M45 is checked as in that step.

For each exclusion where step M45's derivations are the same sum in every case, four bounds for the constant of that sum are compared:

  least     the least constant over all cases, by going through them
  affine    the bound of the step: an affine term, after each constant is rounded up to what all remainders share
  plain     the same without that rounding
  separate  the least value of each row's constant by itself, added up

What is counted was fixed before the first full run, but for the finder on the rows before any unknown is taken out, which was added after it."""
import importlib.util
import re
import sys
from collections import Counter
from functools import reduce
from itertools import product
from math import gcd
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m45", HERE.parent / "m45/measure.py")
assert spec is not None and spec.loader is not None
m45 = importlib.util.module_from_spec(spec)
sys.modules["m45"] = m45
spec.loader.exec_module(m45)

Row = tuple[list[int], int]
SMALL = 6


class Bounds(NamedTuple):
    least: int
    affine: int
    plain: int
    separate: int


class Run(NamedTuple):
    name: str
    unknowns: int
    every: int
    old: str
    cases: int
    old_pivots: int
    old_find: int
    old_check: int
    old_size: int
    one: str
    divides: bool
    pivots: int
    find: int
    check: int
    size: int
    final: str
    direct: str
    bounds: Bounds | None
    ways: int
    old_divides: bool


def sides(rows: list[Row], i: int, d: int) -> list[list[Row]]:
    """The needs, each as one row or as its two bounds."""
    return [[q.lower, q.upper] if isinstance(q, m45.m36.Pair) else [q] for q in m45.m36.needs(rows, i, d)]


def up(d: int, r: Row) -> int:
    g = reduce(gcd, r[0], d)
    return -(-r[1] // g) * g


def plus(rs: list[list[int]]) -> list[int]:
    return [sum(cs) for cs in zip(*rs, strict=True)]


def loose(rows: list[Row], i: int, d: int) -> list[Row]:
    return [(plus([cs for cs, _ in q]), sum(up(d, r) for r in q)) for q in sides(rows, i, d)]


def bounds(rows: list[Row], i: int, d: int, n: int, text: str) -> Bounds | None:
    """The four bounds for `text`, a single sum. None if it isn't one."""
    first, *rest = text.split(";")
    if len(rest) != 1 or first.startswith("/"):
        return None
    qs = sides(rows, i, d)
    parts = [(int(m), int(j)) for m, j in re.findall(r"(\d+)r(\d+)", first)]
    cases = list(product(range(d), repeat=n))

    def constant(q: list[Row], c: tuple[int, ...]) -> int:
        return sum(-(-m45.total(r, c) // d) for r in q)

    return Bounds(min(sum(m * constant(qs[j], c) for m, j in parts) for c in cases), sum(m * up(d, r) for m, j in parts for r in qs[j]),
                  sum(m * r[1] for m, j in parts for r in qs[j]), sum(m * min(constant(qs[j], c) for c in cases) for m, j in parts))


def least(rows: list[Row], i: int, y: tuple[int, ...]) -> int:
    """The least number for the unknown that was taken out, by the guards that bound it from below."""
    low = [(-cs[i], m45.total((cs[:i] + cs[i + 1:], k), y)) for cs, k in rows if cs[i] < 0]
    return int(max([0, *(-(-v // c) for c, v in low)]))


def completed(rows: list[Row], i: int, text: str) -> tuple[int, ...]:
    y = tuple(map(int, text.split(",")))
    return (*y[:i], least(rows, i, y), *y[i:])


def check(name: str, unknowns: int, guards: list[Row], fields: list[str]) -> Run:
    i, d = int(fields[0]), int(fields[1])
    old, evidence, cases, old_pivots, old_find, old_check, one, new, pivots, find, checked, final, direct = fields[2:]
    n = unknowns - 1
    full = ",".join(map(str, completed(guards, i, evidence))) if old == "point" else evidence
    m45.check(m45.Request(name, unknowns, guards), [*fields[:3], full, cases, old_pivots])
    entries = [e.split("@")[1] for e in evidence.split(" ")] if old == "excluded" else []
    ways = {re.sub(r"=[^;]*", "", t) for t in entries}
    if one == "shared":
        assert m45.derived((n, loose(guards, i, d)), new), name
        assert old != "point" and direct != "point"
        if unknowns <= 4:
            assert not any(all(m45.total(g, y) <= 0 for g in guards) for y in product(range(SMALL), repeat=unknowns)), name
    elif one in ("point", "loose"):
        y = tuple(map(int, new.split(",")))
        assert all(m45.total(row, y) <= 0 for row in loose(guards, i, d))
        assert (one == "point") == all(m45.total(g, completed(guards, i, new)) <= 0 for g in guards), name
        assert one != "point" or old != "excluded"
    assert {old, direct} != {"point", "excluded"}, name
    assert final == ("point" if one == "point" else "shared" if one == "shared" else "cases" if old == "excluded" else old), name
    return Run(name, unknowns, d ** n, old, int(cases), int(old_pivots), int(old_find), int(old_check), len(evidence), one, one == "shared" and "/" in new,
               int(pivots), int(find), int(checked), len(new), final, direct, bounds(guards, i, d, n, entries[0]) if len(ways) == 1 else None, len(ways),
               any("/" in t for t in entries))


def spread(xs: list[int]) -> str:
    ys = sorted(xs)
    return f"median {median(ys):g}, 95% {ys[len(ys) * 95 // 100]}, most {ys[-1]}, sum {sum(ys)}" if ys else "none"


def table(title: str, runs: list[Run]) -> None:
    print(f"\n== {title}: {len(runs)} searches")
    print(f"  step M45 and one derivation: {dict(Counter((x.old, x.one) for x in runs))}")
    print(f"  settle: {dict(Counter(x.final for x in runs))}; the finder before any unknown is taken out: {dict(Counter((x.final, x.direct) for x in runs))}")
    both = [x for x in runs if x.old == "excluded" and x.one == "shared"]
    print(f"  excluded in both ways: {len(both)}, by a derivation with a division {sum(x.divides for x in both)}; cases {spread([x.every for x in both])}")
    print(f"    evidence, characters: {spread([x.old_size for x in both])}; one: {spread([x.size for x in both])}")
    print(f"    check, ns: {spread([x.old_check for x in both])}; one: {spread([x.check for x in both])}")
    print(f"    find, ns: {spread([x.old_find for x in both])}; one: {spread([x.find for x in both])}")
    print(f"    steps: {spread([x.old_pivots for x in both])}; one: {spread([x.pivots for x in both])}")
    print(f"  find and check, all searches, ns: step M45 {sum(x.old_find + x.old_check for x in runs)}; "
          f"settle {sum(x.find + x.check + (x.old_find + x.old_check if x.one in ('loose', 'stopped') else 0) for x in runs)}")
    out = [x for x in runs if x.old == "excluded"]
    print(f"  exclusions of step M45: {len(out)}; the same steps in every case {sum(x.ways == 1 for x in out)}, of them one derivation for all "
          f"{sum(x.ways == 1 and x.one == 'shared' for x in out)}; other steps {sum(x.ways > 1 for x in out)}, of them {sum(x.ways > 1 and x.one == 'shared' for x in out)}")
    print(f"    with a division in some case: {sum(x.old_divides for x in out)}, of them with the same steps in every case {sum(x.old_divides and x.ways == 1 for x in out)}")
    bs = [x.bounds for x in out if x.bounds]
    assert all(b.least > 0 and b.affine >= b.plain for b in bs)
    print(f"    one sum in every case: {len(bs)}; bound above 0: affine {sum(b.affine > 0 for b in bs)}, plain {sum(b.plain > 0 for b in bs)}, separate {sum(b.separate > 0 for b in bs)}")
    print(f"    not by the affine bound: {[(x.name, *x.bounds) for x in out if x.bounds and x.bounds.affine <= 0]}")
    print(f"  by cases only: {[(x.name, x.every, x.ways, x.direct) for x in runs if x.final == 'cases']}")


def main() -> None:
    out, cap = Path(sys.argv[1]), int(sys.argv[2])
    everything: list[Run] = []
    for name, rs in m45.requests().items():
        by_name = {r.name: r for r in rs}
        lines = [line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()]
        want = [(r.name, str(i), str(d)) for r in rs for i in range(1, r.unknowns) for d in (2, 3, 4) if all(cs[i] in (0, d, -d) for cs, _ in r.guards)]
        assert [tuple(f[:3]) for f in lines] == want
        runs = [check(f[0], by_name[f[0]].unknowns, by_name[f[0]].guards, f[1:]) for f in lines]
        everything += runs
        table(name, runs)
    table("all", everything)
    late = [x for x in everything if x.old == "stopped"]
    print(f"\nwithout an answer by step M45, at most {cap} cases: {len(late)}; now {dict(Counter(x.final for x in late))}; cases {spread([x.every for x in late])}")
    print(f"{len(everything)} replies agree")


if __name__ == "__main__":
    main()
