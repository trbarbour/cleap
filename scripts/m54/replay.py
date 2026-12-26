#!/usr/bin/env python3
"""Step M54: finds certificates, and checks what `m54` says about them (PROTOCOL.md).

    replay.py propose DIR LIMIT    writes DIR/SET.in for `m54 runs` and DIR/checks.in for `m54 checks`, with the replies that are expected
    replay.py compare DIR LIMIT    compares the replies with those, checks them, and counts

The search here is a heuristic. Only Lean's check lets a row go."""
import sys
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import gcd
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m42"), str(HERE.parent / "m35")]
# Step M42's script comes first: `cases` puts another module of that name on the path.
from summary import RULES, Run, again, holds, interval, rational, spread  # noqa: E402
from cases import Request, Row, known, requests  # noqa: E402

Fixed = tuple[tuple[int, ...], int]
SAMPLE = 500
SETS = ("unbounded", "box", "fresh", "unit", "sparse")


class Drop(NamedTuple):
    place: int
    times: int
    others: tuple[int, ...]

    def text(self) -> str:
        return f"{self.place}:{self.times}:{','.join(map(str, self.others))}"


def total(others: tuple[int, ...], rows: list[Fixed]) -> Fixed:
    n = len(rows[0][0]) if rows else 0
    return tuple(sum(m * cs[j] for m, (cs, _) in zip(others, rows)) for j in range(n)), sum(m * k for m, (_, k) in zip(others, rows))


def why(rounding: bool, rows: list[Fixed], d: Drop) -> str:
    """Lean's check once more, written independently."""
    if d.place >= len(rows):
        return f"row {len(rows)}"
    r, stay = rows[d.place], rows[:d.place] + rows[d.place + 1:]
    if d.times == 0:
        return "zero"
    if len(d.others) != len(stay):
        return f"multipliers {len(stay)} {len(d.others)}"
    cs, k = total(d.others, stay) if stay else ((0,) * len(r[0]), 0)
    for j, (a, b) in enumerate(zip(r[0], cs, strict=True)):
        if d.times * a > b:
            return f"coefficient {j} {d.times * a} {b}"
    return "accepted" if d.times * r[1] < k + (d.times if rounding else 1) else f"constant {d.times * r[1]} {k}"


@cache
def search(r: Fixed, others: tuple[Fixed, ...], rounding: bool) -> tuple[int, tuple[int, ...]] | None:
    """Multipliers that show `r` from the others, or a contradiction between the others (then the first is 0), or nothing. Elimination over the rational numbers from the
    others, `0 <= x` and the opposite of `r`: `r > 0`, or `r >= 1` with rounding. Each row carries the multipliers that it was made with."""
    n, k = len(r[0]), len(others)

    def unit(i: int) -> tuple[int, ...]:
        return tuple(int(i == j) for j in range(k + 1))
    rows = [(tuple(-c for c in r[0]), -r[1] + int(rounding), not rounding, unit(0)), *((cs, c, False, unit(i + 1)) for i, (cs, c) in enumerate(others)),
            *((tuple(-int(i == j) for j in range(n)), 0, False, (0,) * (k + 1)) for i in range(n))]
    for _ in range(n):
        lower, upper = [q for q in rows if q[0][-1] < 0], [q for q in rows if q[0][-1] > 0]
        out: dict[tuple[int, ...], tuple[tuple[int, ...], int, bool, tuple[int, ...]]] = {}
        for cs, c, strict, ms in [(q[0][:-1], *q[1:]) for q in rows if q[0][-1] == 0] + [
                (tuple(u[0][-1] * a - lo[0][-1] * b for a, b in zip(lo[0][:-1], u[0][:-1], strict=True)), u[0][-1] * lo[1] - lo[0][-1] * u[1], lo[2] or u[2],
                 tuple(u[0][-1] * a - lo[0][-1] * b for a, b in zip(lo[3], u[3], strict=True))) for lo in lower for u in upper]:
            g = gcd(*cs, c, *ms) or 1
            cs, c, ms = tuple(a // g for a in cs), c // g, tuple(a // g for a in ms)
            if cs not in out or (c, strict) > out[cs][1:3]:
                out[cs] = cs, c, strict, ms
        rows = list(out.values())
    bad = sorted((ms for _, c, strict, ms in rows if c > 0 or (c == 0 and strict)), key=lambda ms: ms[0] == 0)
    return (bad[0][0], bad[0][1:]) if bad else None


def fix(rows: list[Row]) -> list[Fixed]:
    return [(tuple(cs), k) for cs, k in rows]


class Plan(NamedTuple):
    drops: tuple[Drop, ...]
    rounded: int
    left: tuple[int, ...]
    contradiction: tuple[int, ...] | None


@cache
def plan(way: str, rows: tuple[Fixed, ...]) -> Plan:
    """The certificates for one list of rows: `single` as step M42's `pointwise`, `exact` then with several rows, `rounding` then with rounding as well."""
    here, drops, rounded, contradiction = list(range(len(rows))), list[Drop](), 0, None

    def go(i: int, rounding: bool, times: int, others: tuple[int, ...]) -> None:
        d = Drop(here.index(i), times, others)
        assert why(rounding, [rows[j] for j in here], d) == "accepted", (rows, d)
        drops.append(d)
        here.remove(i)
    # Which rows `pointwise` leaves: equal ones are told apart by their place, and the last of them stays.
    kept = RULES["pointwise"]([(list(cs), k) for cs, k in rows])
    stay: list[int] = []
    for i in reversed(range(len(rows))):
        if len(stay) < len(kept) and fix([kept[-1 - len(stay)]])[0] == rows[i]:
            stay.append(i)
    for i in [i for i in here if i not in stay]:
        r = rows[i]
        support = None if r[1] <= 0 and all(c <= 0 for c in r[0]) else next(
            j for j in stay if r[1] <= rows[j][1] and all(a <= b for a, b in zip(r[0], rows[j][0], strict=True)))
        go(i, False, 1, tuple(int(j == support) for j in here if j != i))
    for rounding in {"single": [], "exact": [False], "rounding": [False, True]}[way]:
        for i in list(here):
            found = search(rows[i], tuple(rows[j] for j in here if j != i), rounding)
            if found and found[0]:
                go(i, rounding, *found)
                rounded += rounding
            elif found:
                contradiction = found[1]
    return Plan(tuple(drops), rounded, tuple(here), contradiction)


class Seen(NamedTuple):
    run: Run
    plans: list[tuple[tuple[Fixed, ...], Plan]]


def follow(r: Request, order: tuple[int, ...], limit: int, way: str) -> Seen:
    plans: list[tuple[tuple[Fixed, ...], Plan]] = []

    def clean(rows: list[Row]) -> list[Row]:
        p = plan(way, tuple(fix(rows)))
        plans.append((tuple(fix(rows)), p))
        return [rows[i] for i in p.left]
    return Seen(again(r, order, limit, clean), plans)


def sets() -> dict[str, list[Request]]:
    """The difficult requests as they are, though some have the same system for different values, as in the counts of steps M42 and M52."""
    drawn = requests()
    return {kind: [h.request for h in known() if h.kind == kind] for kind in ("unbounded", "box")} | {
        s: drawn[s][:SAMPLE] for s in ("fresh", "unit", "sparse")}


WAYS = ("pointwise", "single", "exact", "rounding")
Key = tuple[str, tuple[int, ...], str]


def everything(rs: list[Request], limit: int) -> dict[Key, Seen]:
    out: dict[Key, Seen] = {}
    for r in {r.name: r for r in rs}.values():
        for o in permutations(range(1, r.unknowns)):
            for way in WAYS:
                out[r.name, o, way] = Seen(again(r, o, limit, RULES["pointwise"]), []) if way == "pointwise" else follow(r, o, limit, way)
    return out


def text(rows: tuple[Fixed, ...]) -> str:
    return ";".join(f"{','.join(map(str, cs))}:{k}" for cs, k in rows)


def steps(all_: dict[Key, Seen]) -> list[tuple[bool, tuple[Fixed, ...], Drop]]:
    """Every distinct deletion with the rows of its moment."""
    out: dict[tuple[bool, tuple[Fixed, ...], Drop], None] = {}
    for (_, _, way), seen in all_.items():
        for rows, p in seen.plans:
            here = rows
            for i, d in enumerate(p.drops):
                out[i >= len(p.drops) - p.rounded, here, d] = None
                here = here[:d.place] + here[d.place + 1:]
    return list(out)


def changed(rounding: bool, rows: tuple[Fixed, ...], d: Drop) -> list[tuple[bool, tuple[Fixed, ...], Drop]]:
    """The certificate, and wrong or doubtful ones made from it."""
    first = next((i for i, m in enumerate(d.others) if m), None)
    drops = [d, d._replace(times=0), d._replace(times=d.times + 1), d._replace(place=len(rows)), d._replace(others=d.others[:-1]), d._replace(others=(*d.others, 0)),
             d._replace(place=(d.place + 1) % len(rows))]
    if first is not None:
        drops.append(d._replace(others=tuple(m - (i == first) for i, m in enumerate(d.others))))
    return [(rounding, rows, x) for x in drops] + ([(False, rows, d)] if rounding else [])


def controls(all_: dict[str, dict[Key, Seen]]) -> list[tuple[bool, tuple[Fixed, ...], Drop]]:
    out = [c for name in ("unbounded", "box") for s in steps(all_[name]) for c in changed(*s)]
    # Contradictions between the other rows, as certificates with the multiplier 0 for a row 0 that is put in front.
    for seen in all_.values():
        for rows, p in dict.fromkeys(x for s in seen.values() for x in s.plans if x[1].contradiction is not None):
            for i in p.left:
                found = search(rows[i], tuple(rows[j] for j in p.left if j != i), False)
                if found and not found[0]:
                    here = tuple(rows[j] for j in p.left)
                    out.append((False, here, Drop(p.left.index(i), *found)))
    return list(dict.fromkeys(out))


def answer(c: tuple[bool, tuple[Fixed, ...], Drop]) -> str:
    rounding, rows, d = c
    stay = list(rows[:d.place] + rows[d.place + 1:])
    cs, k = total(d.others, stay)
    return f"{why(rounding, list(rows), d)}\t{str(all(x >= 0 for x in cs) and k > 0).lower()}"


NAMES = {False: "exact", True: "rounding"}


def propose(out: Path, limit: int) -> None:
    all_ = {name: everything(rs, limit) for name, rs in sets().items()}
    for name, rs in sets().items():
        by = {r.name: r for r in rs}
        with (out / f"{name}.in").open("w") as f:
            for (x, o, way), seen in all_[name].items():
                r = by[x]
                plans = [] if way == "pointwise" else [NAMES[way == "rounding"], *(";".join(d.text() for d in p.drops) for _, p in seen.plans)]
                f.write("\t".join([x, str(r.unknowns), text(tuple(fix(r.guards))), ",".join(map(str, o)), way, *plans]) + "\n")
    (out / "checks.in").write_text("".join(f"{NAMES[a]}\t{text(rows)}\t{d.text()}\n" for a, rows, d in controls(all_)))


def ends(s: Seen) -> bool:
    return s.run.rows is not None


def show(name: str, rs: list[Request], all_: dict[Key, Seen], limit: int) -> None:
    groups = [[(r.name, o) for o in permutations(range(1, r.unknowns))] for r in rs]
    orders = [k for g in groups for k in g]
    print(f"{name}: {len(rs)} requests, {len(orders)} orders")
    by = {r.name: r for r in rs}
    full = {k: again(by[k[0]], k[1], limit, rational).rows is not None for k in dict.fromkeys(orders)}
    for way in WAYS:
        per = [[ends(all_[k[0], k[1], way]) for k in g] for g in groups]
        print(f"  {way}: requests every/some/no order ends {sum(map(all, per))}/{sum(any(p) and not all(p) for p in per)}/{sum(not any(p) for p in per)}; "
              f"orders {dict(Counter(all_[x, o, way].run.reply[0] for x, o in orders))}")
    print(f"  step M42's `rational`, which also uses contradictions: orders that end {sum(full[k] for k in orders)}")
    for a, b in [("pointwise", "exact"), ("exact", "rounding")]:
        p, q = [ends(all_[x, o, a]) for x, o in orders], [ends(all_[x, o, b]) for x, o in orders]
        gained = dict.fromkeys(k[0] for k, s, t in zip(orders, p, q, strict=True) if t and not s)
        print(f"  ended by {b} and not by {a}: {sum(t and not s for s, t in zip(p, q, strict=True))}, in {len(gained)} requests{': ' + ' '.join(gained) if len(gained) < 12 else ''}; "
              f"the other way: {sum(s and not t for s, t in zip(p, q, strict=True))}")
    common = [k for k in orders if all(ends(all_[k[0], k[1], w]) for w in WAYS)]
    for way in WAYS:
        mine = [all_[x, o, way].run for x, o in common]
        if mine:
            print(f"  {way}, in the {len(common)} orders that all end: made {spread([max(s.made) for s in mine])}; left {spread([max(s.left) for s in mine])}")
    for way in ("exact", "rounding"):
        some = [k for k in orders if any(p.contradiction is not None for _, p in all_[k[0], k[1], way].plans)]
        names = {k[0] for k in some}
        never = {r.name for r in rs} - {k[0] for k in orders if ends(all_[k[0], k[1], way])}
        print(f"  {way}: orders with rows that contradict each other at some moment {len(some)}, of which refused {sum(not ends(all_[k[0], k[1], way]) for k in some)}; "
              f"requests {len(names)}, of which without an order that ends {len(names & never)}")
    several = [(a, rows, d) for a, rows, d in steps(all_) if a or d.times > 1 or sum(d.others) > 1]
    if several:
        print(f"  different deletions beyond `pointwise`: {len(several)}, with rounding {sum(a for a, _, _ in several)}; rows used {dict(sorted(Counter(sum(m > 0 for m in d.others) for _, _, d in several).items()))}; "
              f"multiplier of the row 1 in {sum(d.times == 1 for _, _, d in several)}, largest {max(d.times for _, _, d in several)}; largest other {max(max(d.others) for _, _, d in several)}")


def compare(out: Path, limit: int) -> None:
    all_ = {name: everything(rs, limit) for name, rs in sets().items()}
    for name, rs in sets().items():
        by = {r.name: r for r in rs}
        lines = [x.split("\t") for x in (out / f"{name}.out").read_text().splitlines()]
        values: dict[str, set[object]] = {}
        for ((x, o, way), seen), line in zip(all_[name].items(), lines, strict=True):
            assert line == [x, ",".join(map(str, o)), way, *seen.run.reply], (x, o, way, seen.run.reply, line)
            if way == "single":
                assert seen.run == all_[name][x, o, "pointwise"].run, (x, o)
            if seen.run.rows is not None:
                values.setdefault(x, set()).add(interval(seen.run.rows))
                assert seen.run.reply[3] == "-" or holds(by[x].guards, list(map(int, seen.run.reply[3].split(",")))), (x, o, way)
        assert all(len(v) == 1 for v in values.values()), name
        empty = {x for (x, _, _), seen in all_[name].items() if any(p.contradiction is not None for _, p in seen.plans)}
        assert all(values[x] == {None} for x in empty & values.keys()), name
        show(name, rs, all_[name], limit)
    cs = controls(all_)
    replies = (out / "checks.out").read_text().splitlines()
    points = 0
    for c, reply in zip(cs, replies, strict=True):
        assert reply == answer(c), (c, reply)
        reason, contradiction = reply.split("\t")
        _, rows, d = c
        if reason == "accepted" or contradiction == "true":
            stay = rows[:d.place] + rows[d.place + 1:]
            for y in product(range(4), repeat=len(rows[0][0])):
                if all(sum(a * b for a, b in zip(s, y, strict=True)) + k <= 0 for s, k in stay):
                    points += 1
                    assert contradiction != "true" and sum(a * b for a, b in zip(rows[d.place][0], y, strict=True)) + rows[d.place][1] <= 0, (c, y)
    print(f"certificates and changed ones: {len(cs)}, replies {dict(Counter(x.split()[0] for x in replies))}; "
          f"contradictions {sum(x.endswith('true') for x in replies)}; {points} points tried")


if __name__ == "__main__":
    {"propose": propose, "compare": compare}[sys.argv[1]](Path(sys.argv[2]), int(sys.argv[3]))
