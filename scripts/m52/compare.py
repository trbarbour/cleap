#!/usr/bin/env python3
"""Step M52: checks the replies of `m52` and counts them (PROTOCOL.md).

    compare.py DIR LIMIT"""
import sys
from collections import Counter
from itertools import groupby, permutations
from math import gcd
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m42"), str(HERE.parent / "m35")]
# Step M42's script comes first: `cases` puts another module of that name on the path.
from summary import RULES, Clean, Interval, Run, again, holds, interval, spread  # noqa: E402
from cases import FILES, Request, Row, known, requests  # noqa: E402

pointwise = RULES["pointwise"]


def norm(r: Row) -> Row:
    cs, k = r
    g = gcd(*cs)
    return ([c // g for c in cs], -(-k // g)) if g else r


WAYS: dict[str, Clean] = {
    "plain": RULES["plain"], "simple": RULES["simple"], "pointwise": pointwise,
    "normal": lambda rows: pointwise([norm(r) for r in rows]),
    "around": lambda rows: pointwise([norm(r) for r in pointwise(rows)]),
}


class Seen(NamedTuple):
    run: Run
    bits: int


def bits(rows: list[Row]) -> int:
    return max((abs(x).bit_length() for cs, k in rows for x in [*cs, k]), default=0)


def watched(r: Request, order: tuple[int, ...], limit: int, clean: Clean) -> Seen:
    """The run, with the most bits of a number in a row as it is made or left."""
    most = 0

    def clean_(rows: list[Row]) -> list[Row]:
        nonlocal most
        left = clean(rows)
        most = max(most, bits(rows), bits(left))
        return left
    run = again(r, order, limit, clean_)
    return Seen(run, most)


Runs = dict[tuple[tuple[int, ...], str], Seen]


def check(r: Request, lines: list[list[str]], limit: int) -> Runs:
    orders = list(permutations(range(1, r.unknowns)))
    keys = [(o, way) for o in orders for way in WAYS]
    assert [(line[1], line[2]) for line in lines] == [(",".join(map(str, o)), way) for o, way in keys], r.name
    runs: Runs = {}
    values: set[Interval] = set()
    for (order, way), line in zip(keys, lines, strict=True):
        seen = runs[order, way] = watched(r, order, limit, WAYS[way])
        run, plain = seen.run, runs[order, "plain"].run
        assert run.reply == line[3:], (r.name, order, way, run.reply, line)
        if plain.rows is not None:
            assert run.rows is not None and all(a <= b for a, b in zip(run.made, plain.made, strict=True)) and run.reply[3] == plain.reply[3], (r.name, order)
        if run.rows is not None:
            values.add(interval(run.rows))
            assert run.reply[3] == "-" or holds(r.guards, list(map(int, run.reply[3].split(",")))), (r.name, line)
    assert len(values) <= 1, (r.name, values)
    return runs


def show(name: str, all_: list[Runs]) -> None:
    orders = [(runs, o) for runs in all_ for o in dict.fromkeys(o for o, _ in runs)]
    print(f"{name}: {len(all_)} requests, {len(orders)} orders")

    def ended(way: str) -> list[bool]:
        return [runs[o, way].run.rows is not None for runs, o in orders]
    for way in WAYS:
        per = [[s.run.rows is not None for (_, w), s in runs.items() if w == way] for runs in all_]
        some = sum(any(p) and not all(p) for p in per)
        print(f"  {way}: requests every/some/no order ends {sum(map(all, per))}/{some}/{sum(not any(p) for p in per)}; "
              f"orders {dict(Counter(runs[o, way].run.reply[0] for runs, o in orders))}")
    for a, b in [("plain", "normal"), ("simple", "normal"), ("pointwise", "normal"), ("pointwise", "around"), ("normal", "around")]:
        x, y = ended(a), ended(b)
        print(f"  ended by {b} and not by {a}: {sum(q and not p for p, q in zip(x, y, strict=True))}; the other way: {sum(p and not q for p, q in zip(x, y, strict=True))}")
    both = [(runs, o) for (runs, o), p, q in zip(orders, ended("pointwise"), ended("normal"), strict=True) if p and q]
    plain = [(runs, o) for runs, o in orders if runs[o, "plain"].run.rows is not None]
    for title, common, ways in [("plain", plain, list(WAYS)), ("pointwise and normal", both, ["pointwise", "normal"])]:
        print(f"  in the {len(common)} orders that end with {title} (median / 99% / most):")
        for way in ways:
            mine = [runs[o, way] for runs, o in common]
            print(f"    {way}: made {spread([max(s.run.made) for s in mine])}; left {spread([max(s.run.left) for s in mine])}; "
                  f"at the end {spread([s.run.left[-1] for s in mine])}; bits {spread([s.bits for s in mine])}")


def main() -> None:
    out, limit = Path(sys.argv[1]), int(sys.argv[2])
    drawn = requests()
    for name in FILES:
        rs = drawn[name]
        with (out / f"{name}.out").open() as file:
            groups = groupby((line.rstrip("\n").split("\t") for line in file), key=lambda line: line[0])
            seen = {r.name: check(r, list(g), limit) for r, (k, g) in zip(rs, groups, strict=True) if r.name == k}
        assert len(seen) == len(rs)
        if name != "known":
            show(name, list(seen.values()))
            continue
        for kind in ("unbounded", "box"):
            names = [h.request.name for h in known() if h.kind == kind]
            show(kind, [seen[x] for x in names])
            for x in dict.fromkeys(names):
                ends = {way: sum(s.run.rows is not None for (_, w), s in seen[x].items() if w == way) for way in WAYS}
                if any(ends.values()):
                    print(f"  {x}: orders that end {ends}")


if __name__ == "__main__":
    main()
