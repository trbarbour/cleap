#!/usr/bin/env python3
"""Step M42: checks the runs of `m42` and counts them.

    summary.py DIR LIMIT

Each reply is computed again here from the guards: the reason, the numbers of rows, the last rows and the point. Then, for each order:
- where step M35's driver ends, every rule ends, never with more rows made after a link, and with the same point (`run_of_run`, `run_lift_same`);
- all rules and orders of a request that end allow the same values of the first unknown (`run_perm`).
For the requests of step M25, three stronger ways to clean are tried, which only this script has:
  scaled    a row is first divided by the common divisor of its coefficients, with the constant rounded up; then as `simple`
  rational  a row goes if the others and `0 <= x` imply it over the rational numbers; this is decided exactly, by elimination
  both      `scaled`, then `rational`"""
import sys
from collections import Counter
from collections.abc import Callable
from itertools import groupby, permutations
from math import gcd
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m35")]
from cases import FILES, Request, Row, known, requests  # noqa: E402

Clean = Callable[[list[Row]], list[Row]]
Interval = tuple[int, int | None] | None


def negative(r: Row) -> bool:
    return r[1] <= 0 and all(c <= 0 for c in r[0])


def sweep(alone: Callable[[Row], bool], follows: Callable[[Row, Row], bool]) -> Clean:
    """`follows(r, s)`: the row r follows from the row s."""
    def clean(rows: list[Row]) -> list[Row]:
        left: list[Row] = []
        for r in reversed(rows):
            if not alone(r) and not any(follows(r, s) for s in left):
                left = [r] + [s for s in left if not follows(s, r)]
        return left
    return clean


def never(_: Row) -> bool:
    return False


def weaker(r: Row, s: Row) -> bool:
    return r[0] == s[0] and r[1] <= s[1]


simple = sweep(negative, weaker)


def scaled(rows: list[Row]) -> list[Row]:
    out: list[Row] = []
    for cs, k in rows:
        g = gcd(*cs)
        out.append(([c // g for c in cs], -(-k // g)) if g else (cs, k))
    return simple(out)


def solvable(rows: list[tuple[list[int], int, bool]]) -> bool:
    """Whether rational numbers satisfy all `cs * x + k <= 0`, or `< 0` where the flag says so. By elimination of the last unknown."""
    if not rows:
        return True
    if not rows[0][0]:
        return all(k < 0 or (k == 0 and not strict) for _, k, strict in rows)
    lower, upper = [r for r in rows if r[0][-1] < 0], [r for r in rows if r[0][-1] > 0]
    out: dict[tuple[int, ...], tuple[int, bool]] = {}
    for cs, k, strict in [(cs[:-1], k, s) for cs, k, s in rows if cs[-1] == 0] + [
            ([a * u[0][-1] - b * lo[0][-1] for a, b in zip(lo[0][:-1], u[0][:-1], strict=True)], lo[1] * u[0][-1] - u[1] * lo[0][-1], lo[2] or u[2])
            for lo in lower for u in upper]:
        # The same left side up to a positive factor would be enough. Equal ones, after division by all common divisors, are kept once.
        g = gcd(*cs, k)
        cs, k = ([c // g for c in cs], k // g) if g else (cs, k)
        out[tuple(cs)] = max((k, strict), out.get(tuple(cs), (k, strict)))
    return solvable([(list(cs), k, strict) for cs, (k, strict) in out.items()])


def rational(rows: list[Row]) -> list[Row]:
    left = simple(rows)
    for r in list(left):
        others = [s for s in left if s is not r]
        n = len(r[0])
        signs = [([-int(i == j) for j in range(n)], 0, False) for i in range(n)]
        if not solvable([(cs, k, False) for cs, k in others] + signs + [([-c for c in r[0]], -r[1], True)]):
            left = others
    return left


RULES: dict[str, Clean] = {
    "plain": lambda rows: rows,
    "duplicates": sweep(never, lambda r, s: r == s),
    "weaker": sweep(never, weaker),
    "natural": sweep(negative, lambda r, s: False),
    "simple": simple,
    "pointwise": sweep(negative, lambda r, s: r[1] <= s[1] and all(a <= b for a, b in zip(r[0], s[0], strict=True))),
}
MORE: dict[str, Clean] = {"scaled": scaled, "rational": rational, "both": lambda rows: rational(scaled(rows))}


class Run(NamedTuple):
    reply: list[str]
    made: list[int]
    left: list[int]
    rows: list[Row] | None


def holds(rows: list[Row], y: list[int]) -> bool:
    return all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in rows)


def again(r: Request, order: tuple[int, ...], limit: int, clean: Clean) -> Run:
    names, rows = list(range(r.unknowns)), clean(r.guards)
    steps: list[tuple[int, list[Row]]] = []
    made, left = [len(r.guards)], [len(rows)]
    for after, x in enumerate(order):
        i = names.index(x)
        bad = next((j for j, (cs, _) in enumerate(rows) if cs[i] not in (-1, 0, 1)), None)
        if bad is not None:
            return Run(["unsupported", f"{x},{after},{bad}", str(rows[bad][0][i])], made, left, None)
        free, lower, upper = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, -1, 1))
        new = free + upper + [([a + b for a, b in zip(lo, up, strict=True)], k + m) for lo, k in lower for up, m in upper]
        if len(new) > limit:
            return Run(["rows", f"{x},{after}", str(len(new))], made, left, None)
        steps.append((i, lower))
        names.remove(x)
        rows = clean(new)
        made.append(len(new))
        left.append(len(rows))
    least = next((v for v in range(61) if holds(rows, [v])), None)
    point = "-"
    if least is not None:
        y = [least]
        for i, lower in reversed(steps):
            y.insert(i, max([0, *(sum(c * x for c, x in zip(cs, y, strict=True)) + k for cs, k in lower)]))
        point = ",".join(map(str, y))
    counts = ",".join(f"{a}/{b}" for a, b in zip(made, left, strict=True))
    return Run(["done", counts, ";".join(f"{cs[0]}:{k}" for cs, k in rows), point], made, left, rows)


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


Runs = dict[tuple[tuple[int, ...], str], Run]


def check(r: Request, lines: list[list[str]], limit: int) -> Runs:
    orders = list(permutations(range(1, r.unknowns)))
    assert [(line[1], line[2]) for line in lines] == [(",".join(map(str, o)), rule) for o in orders for rule in RULES], r.name
    runs: Runs = {}
    values: set[Interval] = set()
    for (order, rule), line in zip(((o, rule) for o in orders for rule in RULES), lines, strict=True):
        run = runs[order, rule] = again(r, order, limit, RULES[rule])
        assert run.reply == line[3:], (r.name, order, rule, run.reply, line)
        plain = runs[order, "plain"]
        if plain.rows is not None:
            assert run.rows is not None and all(a <= b for a, b in zip(run.made, plain.made, strict=True)) and run.reply[3] == plain.reply[3], (r.name, order)
        if run.rows is not None:
            values.add(interval(run.rows))
            assert run.reply[3] == "-" or holds(r.guards, list(map(int, run.reply[3].split(",")))), (r.name, line)
    assert len(values) <= 1, (r.name, values)
    return runs


def spread(xs: list[int]) -> str:
    return f"{median(xs):g} / {sorted(xs)[len(xs) * 99 // 100]} / {max(xs)}" if xs else "-"


def show(name: str, all_: list[Runs], rules: list[str]) -> None:
    print(f"{name}: {len(all_)} requests, guards {spread([rs.made[0] for runs in all_ for rs in list(runs.values())[:1]])} (median / 99% / most)")
    both = [{o for o, rule in runs if rule == "plain" and runs[o, rule].rows is not None} for runs in all_]
    for rule in rules:
        mine = [{o: run for (o, x), run in runs.items() if x == rule} for runs in all_]
        ends = [sum(run.rows is not None for run in m.values()) for m in mine]
        every, some = sum(e == len(m) for e, m in zip(ends, mine, strict=True)), sum(0 < e < len(m) for e, m in zip(ends, mine, strict=True))
        kinds = Counter(run.reply[0] for m in mine for run in m.values())
        same = [m[o] for m, os in zip(mine, both, strict=True) for o in os]
        print(f"  {rule}: requests every/some/no order ends {every}/{some}/{len(all_) - every - some}; orders {dict(kinds)}")
        print(f"    in the {len(same)} orders that end without cleaning: peak made {spread([max(r.made) for r in same])}; "
              f"peak left {spread([max(r.left) for r in same])}; at the end {spread([r.left[-1] for r in same])}")
        if rule != "plain":
            new = [m[o] for m, os in zip(mine, both, strict=True) for o in m if o not in os and m[o].rows is not None]
            why = Counter(runs[o, "plain"].reply[0] for runs, m, os in zip(all_, mine, both, strict=True) for o in m if o not in os and m[o].rows is not None)
            print(f"    orders that end only with cleaning: {len(new)}, without it {dict(why)}")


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
            show(name, list(seen.values()), list(RULES))
            continue
        byname = {r.name: r for r in rs}
        for kind in ("unbounded", "box"):
            names = [h.request.name for h in known() if h.kind == kind]
            for x in names:
                for order in permutations(range(1, byname[x].unknowns)):
                    for rule, clean in MORE.items():
                        seen[x][order, rule] = again(byname[x], order, limit, clean)
            show(kind, [seen[x] for x in names], [*RULES, *MORE])
            starts = {rule: sum(seen[x][next(iter(seen[x]))[0], rule].left[0] < len(byname[x].guards) for x in names) for rule in [*RULES, *MORE]}
            print(f"  different systems: {len(set(names))}")
            print(f"  requests that lose a guard before the first link: {starts}")
            for x in dict.fromkeys(names):
                ended = {rule: sum(run.rows is not None for (_, y), run in seen[x].items() if y == rule) for rule in [*RULES, *MORE]}
                if any(ended.values()):
                    print(f"  {x}: orders that end {ended}")
                    for order in permutations(range(1, byname[x].unknowns)):
                        print(f"    {order}: " + "; ".join(f"{rule} {seen[x][order, rule].reply[1]}" for rule in ("plain", "simple", "rational")))


if __name__ == "__main__":
    main()
