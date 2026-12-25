#!/usr/bin/env python3
"""Step M35: checks the runs of `m35` and counts them.

    summary.py DIR LIMIT

Each reply is computed again here from the guards, with its rows, its reason and its point. Then:
- all orders of a request that come to an end must allow the same values of the first unknown (`run_perm`), here compared as intervals;
- each point must satisfy the original guards (`lift_holds`);
- for the requests of step M25, the requested value is looked up in the interval.
`tidy` is what the same orders would need if a row were left out where it always holds or where another with the same coefficients says more. The driver
doesn't do this."""
import sys
from collections import Counter
from itertools import groupby, permutations
from pathlib import Path
from statistics import median
from typing import NamedTuple

from cases import FILES, Request, Row, known, requests

Interval = tuple[int, int | None] | None


class Run(NamedTuple):
    reply: list[str]
    counts: list[int]
    rows: list[Row] | None


def project(rows: list[Row], i: int) -> list[Row] | tuple[int, int]:
    """The rows without the unknown i, or the first row that isn't supported with its coefficient."""
    for j, (cs, _) in enumerate(rows):
        if cs[i] not in (-1, 0, 1):
            return j, cs[i]
    free, lower, upper = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, -1, 1))
    return free + upper + [([a + b for a, b in zip(lo, up, strict=True)], k + m) for lo, k in lower for up, m in upper]


def tidy(rows: list[Row]) -> list[Row]:
    best: dict[tuple[int, ...], int] = {}
    for cs, k in rows:
        best[tuple(cs)] = max(k, best.get(tuple(cs), k))
    return [(list(cs), k) for cs, k in best.items() if k > 0 or max(cs) > 0]


def holds(rows: list[Row], y: list[int]) -> bool:
    return all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in rows)


def point(steps: list[tuple[int, list[Row]]], value: int) -> list[int]:
    y = [value]
    for i, rows in reversed(steps):
        lower = [sum(c * x for c, x in zip(cs[:i] + cs[i + 1:], y, strict=True)) + k for cs, k in rows if cs[i] == -1]
        y.insert(i, max([0, *lower]))
    return y


def again(r: Request, order: tuple[int, ...], limit: int, clean: bool = False) -> Run:
    names, rows = list(range(r.unknowns)), tidy(r.guards) if clean else r.guards
    steps: list[tuple[int, list[Row]]] = []
    counts: list[int] = []
    for after, x in enumerate(order):
        i = names.index(x)
        new = project(rows, i)
        if isinstance(new, tuple):
            return Run(["unsupported", f"{x},{after},{new[0]}", str(new[1])], counts, None)
        if len(new) > limit:
            return Run(["rows", f"{x},{after}", str(len(new))], counts, None)
        steps.append((i, rows))
        names.remove(x)
        rows = tidy(new) if clean else new
        counts.append(len(rows))
    least = next((v for v in range(61) if holds(rows, [v])), None)
    text = ";".join(f"{cs[0]}:{k}" for cs, k in rows)
    return Run(["done", ",".join(map(str, counts)), text, "-" if least is None else ",".join(map(str, point(steps, least)))], counts, rows)


def interval(rows: list[Row]) -> Interval:
    """The natural numbers that satisfy rows of one unknown."""
    lo, hi = 0, None
    for (c,), k in rows:
        if c < 0:
            lo = max(lo, -(-k // -c))
        elif c > 0:
            hi = -k // c if hi is None else min(hi, -k // c)
        elif k > 0:
            return None
    return None if hi is not None and hi < lo else (lo, hi)


class Seen(NamedTuple):
    ends: int
    orders: int
    peaks: list[int]
    clean: list[int]
    values: Interval


def check(r: Request, lines: list[list[str]], limit: int) -> Seen:
    orders = list(permutations(range(1, r.unknowns)))
    assert [line[1] for line in lines] == [",".join(map(str, o)) for o in orders], r.name
    peaks: list[int] = []
    clean: list[int] = []
    values: set[Interval] = set()
    for order, line in zip(orders, lines, strict=True):
        run = again(r, order, limit)
        assert run.reply == line[2:], (r.name, order, run.reply, line)
        if run.rows is None:
            continue
        values.add(interval(run.rows))
        peaks.append(max(run.counts))
        if line[5] != "-":
            assert holds(r.guards, list(map(int, line[5].split(",")))), (r.name, line)
        short = again(r, order, limit, clean=True)
        if short.rows is not None:
            assert interval(short.rows) in values, r.name
            clean.append(max(short.counts))
    assert len(values) <= 1, (r.name, values)
    return Seen(len(peaks), len(orders), peaks, clean, values.pop() if values else None)


def spread(xs: list[int]) -> str:
    return f"median {median(xs):g}, 99% {sorted(xs)[len(xs) * 99 // 100]}, most {max(xs)}" if xs else "-"


def show(name: str, rs: list[Request], seen: list[Seen], replies: Counter[str]) -> None:
    all_, some = sum(s.ends == s.orders for s in seen), sum(0 < s.ends < s.orders for s in seen)
    late = sum(s.ends > 0 and any(abs(c) > 1 for cs, _ in r.guards for c in cs[1:]) for r, s in zip(rs, seen, strict=True))
    ended = [s for s in seen if s.ends]
    kinds = Counter("none" if s.values is None else "without an end" if s.values[1] is None else "one" if s.values[0] == s.values[1] else "finite, more" for s in ended)
    print(f"{name}: {len(rs)} requests; every order ends {all_}, some {some}, none {len(rs) - all_ - some}; ends although a hidden coefficient is above one {late}")
    print(f"  orders: {dict(replies)}")
    print(f"  most rows in an order that ends: {spread([p for s in ended for p in s.peaks])}; tidy: {spread([p for s in ended for p in s.clean])}")
    print(f"  the best order of each request: {spread([min(s.peaks) for s in ended])}; the worst: {spread([max(s.peaks) for s in ended])}")
    print(f"  guards at the start: {spread([len(r.guards) for r in rs])}; values: {dict(kinds)}")


def main() -> None:
    out, limit = Path(sys.argv[1]), int(sys.argv[2])
    drawn = requests()
    for name in FILES:
        rs = drawn[name]
        lines = [line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()]
        groups = {k: list(g) for k, g in groupby(lines, key=lambda line: line[0])}
        assert list(groups) == [r.name for r in rs]
        seen = [check(r, groups[r.name], limit) for r in rs]
        if name != "known":
            show(name, rs, seen, Counter(line[2] for line in lines))
            continue
        for kind in ("unbounded", "box"):
            of = dict(zip(groups, seen, strict=True))
            mine = [h for h in known() if h.kind == kind]
            show(kind, [h.request for h in mine], [of[h.request.name] for h in mine], Counter(line[2] for h in mine for line in groups[h.request.name]))
            for r, v, _ in mine:
                s = of[r.name]
                if s.ends:
                    inside = s.values is not None and s.values[0] <= v and (s.values[1] is None or v <= s.values[1])
                    print(f"  {r.name}: {s.ends} of {s.orders} orders, values {s.values}, {v} is {'one' if inside else 'not one'}, most rows {sorted(set(s.peaks))}")


if __name__ == "__main__":
    main()
