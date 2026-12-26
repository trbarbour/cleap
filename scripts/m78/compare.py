#!/usr/bin/env python3
"""Step M78: the changed requests, and the check of the replies of `m78` (PROTOCOL.md).

    compare.py change DIR        DIR/X.in to DIR/X.moved.in, for step M35's requests
    compare.py check DIR LIMIT"""
import sys
from collections import Counter
from itertools import groupby, permutations
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m42"), str(HERE.parent / "m35"), str(HERE.parent / "m26")]
# Step M42's script comes first: `cases` puts another module of that name on the path.
from summary import RULES, Clean, Interval, Run, again, holds, interval, negative, spread, sweep  # type: ignore[import-not-found]  # noqa: E402
from cases import FILES, Request, Row, known, requests  # type: ignore[import-not-found]  # noqa: E402
from check import draws  # type: ignore[import-not-found]  # noqa: E402

LIMITS = (4, 6, 8, 12)


def norm(r: Row) -> Row:
    cs, k = r
    g = gcd(*cs)
    return ([c // g for c in cs], -(-k // g)) if g else r


def covers(s: Row, r: Row) -> bool:
    """Whether some positive multiple of r is at most a multiple of s, number by number, or s can't hold. All factors a / b that fit are an interval."""
    (cs, k), (ds, m) = s, r
    if k > 0 and all(c >= 0 for c in cs):
        return True
    lo, hi = (0, 1), None
    for c, d in [*zip(cs, ds, strict=True), (k, m)]:
        # a c >= b d
        if c == 0:
            if d > 0:
                return False
        elif c > 0:
            if d * lo[1] > lo[0] * c:
                lo = (d, c)
        else:
            if hi is None or -d * hi[1] < hi[0] * -c:
                hi = (-d, -c)
    return hi is None or lo[0] * hi[1] <= hi[0] * lo[1]


def place(r: Row) -> tuple[int, int, list[int]]:
    return sum(map(abs, r[0])), r[1], r[0]


def follows(r: Row, s: Row) -> bool:
    return covers(s, r) and (not covers(r, s) or place(s) <= place(r))


pointwise, scaled = RULES["pointwise"], sweep(negative, follows)
WAYS: dict[str, Clean] = {
    "pointwise": pointwise,
    "around": lambda rows: pointwise([norm(r) for r in pointwise(rows)]),
    "same": lambda rows: RULES["simple"]([norm(r) for r in rows]),
    "scaled": lambda rows: scaled([norm(r) for r in rows]),
}


def impossible(rows: list[Row]) -> bool:
    return len(rows) == 1 and rows[0][1] > 0 and all(c >= 0 for c in rows[0][0])


def stopped_by_impossible(r: Request, order: tuple[int, ...], limit: int) -> bool:
    """Whether `scaled` is refused at a moment when the only row left can't hold. Added after the run."""
    last: list[Row] = []

    def clean(rows: list[Row]) -> list[Row]:
        nonlocal last
        last = WAYS["scaled"](rows)
        return last
    return again(r, order, limit, clean).rows is None and impossible(last)


def change(rs: list[Request], seed: int) -> list[Request]:
    raw = draws(seed)
    out: list[Request] = []
    for r in rs:
        left = [*r.guards, r.guards[0]]
        rows: list[Row] = []
        while left:
            cs, k = left.pop(int(next(raw)) % len(left))
            f = 1 + int(next(raw)) % 3 if any(cs) else 1
            rows.append(([f * c for c in cs], f * k))
        out.append(Request(r.name, r.unknowns, rows))
    return out


Runs = dict[tuple[tuple[int, ...], str], Run]


def check(r: Request, lines: list[list[str]], limit: int) -> Runs:
    keys = [(o, way) for o in permutations(range(1, r.unknowns)) for way in WAYS]
    assert [(line[1], line[2]) for line in lines] == [(",".join(map(str, o)), way) for o, way in keys], r.name
    runs: Runs = {}
    values: set[Interval] = set()
    for (order, way), line in zip(keys, lines, strict=True):
        run = runs[order, way] = again(r, order, limit, WAYS[way])
        assert run.reply == line[3:], (r.name, order, way, run.reply, line)
        if run.rows is not None:
            values.add(interval(run.rows))
            assert run.reply[3] == "-" or holds(r.guards, list(map(int, run.reply[3].split(",")))), (r.name, line)
    assert len(values) <= 1, (r.name, values)
    return runs


def read(path: Path, rs: list[Request], limit: int) -> list[Runs]:
    with path.open() as file:
        groups = groupby((line.rstrip("\n").split("\t") for line in file), key=lambda line: line[0])
        seen = [check(r, list(g), limit) for r, (k, g) in zip(rs, groups, strict=True) if r.name == k]
    assert len(seen) == len(rs)
    return seen


def show(name: str, rs: list[Request], all_: list[Runs], moved: list[Runs], limit: int) -> None:
    orders = [(runs, other, o) for runs, other in zip(all_, moved, strict=True) for o in dict.fromkeys(o for o, _ in runs)]
    print(f"{name}: {len(all_)} requests, {len(orders)} orders")
    solvable = [any(r.rows is not None and interval(r.rows) is not None for r in runs.values()) for runs in all_]
    for way in WAYS:
        done = [[r.rows is not None for (_, w), r in runs.items() if w == way] for runs in all_]
        mine = [runs[o, way] for runs, _, o in orders]
        yes = sum(sum(d) for d, s in zip(done, solvable, strict=True) if s)
        changed = sum((runs[o, way].rows is None) != (other[o, way].rows is None) for runs, other, o in orders)
        print(f"  {way}: requests with an order that ends {sum(map(any, done))}, {sum(any(d) for d, s in zip(done, solvable, strict=True) if s)} of them with a solution; "
              f"orders that end {sum(map(sum, done))}, {yes} with a solution; {dict(Counter(r.reply[0] for r in mine))}")
        print(f"    changed requests: {changed} orders end only before or only after; "
              f"lower limits {', '.join(f'{k}: {sum(r.rows is not None and max(r.made[1:], default=0) <= k for r in mine)}' for k in LIMITS)}")
        if way == "scaled":
            assert changed == 0
            for runs, other, o in orders:
                a, b = runs[o, way], other[o, way]
                if a.rows is not None and b.rows is not None:
                    assert sorted(a.rows) == sorted(b.rows) and a.made[1:] == b.made[1:] and a.left == b.left
    refused = [(r, o) for r, runs in zip(rs, all_, strict=True) for (o, w), run in runs.items() if w == "scaled" and run.rows is None]
    print(f"  refused by scaled: {len(refused)}, of them with one row left that can't hold: {sum(stopped_by_impossible(r, o, limit) for r, o in refused)}")
    for x, y in [("pointwise", "scaled"), ("around", "scaled"), ("same", "scaled"), ("around", "same")]:
        pairs = [(runs[o, x].rows is not None, runs[o, y].rows is not None) for runs, _, o in orders]
        print(f"  ended by {y} and not by {x}: {sum(b and not a for a, b in pairs)}; the other way: {sum(a and not b for a, b in pairs)}")
    both = [runs for runs, _, o in orders if runs[o, "around"].rows is not None and runs[o, "scaled"].rows is not None]
    keys = [o for runs, _, o in orders if runs[o, "around"].rows is not None and runs[o, "scaled"].rows is not None]
    print(f"  in the {len(both)} orders that around and scaled both end (median / 99% / most):")
    for way in ("around", "scaled"):
        mine = [runs[o, way] for runs, o in zip(both, keys, strict=True)]
        print(f"    {way}: made {spread([max(r.made) for r in mine])}, {sum(sum(r.made[1:]) for r in mine)} in all; left {spread([max(r.left) for r in mine])}, {sum(sum(r.left) for r in mine)} in all")


def main() -> None:
    out, drawn = Path(sys.argv[2]), requests()
    moved = {name: change(drawn[name], 780 + i) for i, name in enumerate(FILES)}
    if sys.argv[1] == "change":
        for name in FILES:
            (out / f"{name}.moved.in").write_text("".join(r.line() for r in moved[name]))
        return
    limit = int(sys.argv[3])
    for name in FILES:
        seen, other = read(out / f"{name}.out", drawn[name], limit), read(out / f"{name}.moved.out", moved[name], limit)
        if name != "known":
            show(name, drawn[name], seen, other, limit)
            continue
        at = {r.name: i for i, r in enumerate(drawn[name])}
        for kind in ("unbounded", "box"):
            names = [at[h.request.name] for h in known() if h.kind == kind]
            show(kind, [drawn[name][i] for i in names], [seen[i] for i in names], [other[i] for i in names], limit)


if __name__ == "__main__":
    main()
