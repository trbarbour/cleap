#!/usr/bin/env python3
"""Step M64: the requests of the measurement, and the check of the runs of `m64` (PROTOCOL.md).

    measure.py cases DIR        writes DIR/*.in
    measure.py check DIR LIMIT  computes each reply of DIR/*.out again and prints the counts

The links are computed with step M44's script and the comparison of rows with step M42's. Dividing, the paths, the choices and their work are written again here."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from itertools import permutations, product
from math import gcd
from pathlib import Path
from random import Random
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m44", HERE.parent / "m44/measure.py")
assert spec and spec.loader
m44 = importlib.util.module_from_spec(spec)
sys.modules["m44"] = m44
spec.loader.exec_module(m44)
sys.path[:0] = [str(HERE.parent / "m42"), str(HERE.parent / "m35")]
from summary import RULES  # type: ignore[import-not-found]  # noqa: E402

Row = tuple[list[int], int]
Point = tuple[int, ...]
Clean = Callable[[list[Row]], list[Row]]
SIDES = {"known": (4, 7), "fresh": (4, 7), "wide": (4, 7), "more": (2, 3)}
LINKS = 10000
pointwise: Clean = RULES["pointwise"]


def norm(r: Row) -> Row:
    cs, k = r
    g = gcd(*cs)
    return ([c // g for c in cs], -(-k // g)) if g else r


def divided(rows: list[Row]) -> list[Row]:
    return [norm(r) for r in rows]


WAYS: dict[str, Clean] = {"asis": lambda rows: rows, "divided": divided, "compared": pointwise, "around": lambda rows: pointwise(divided(pointwise(rows)))}
POLICIES: dict[str, Callable[[list[Row]], int] | None] = {
    "written": None, "rows": len, "bits": lambda rows: sum(abs(x).bit_length() for cs, k in rows for x in [*cs, k])}


def requests() -> dict[str, list[m44.Request]]:  # type: ignore[name-defined]
    return {**m44.requests(), "more": list(more())}


def more() -> Iterator[m44.Request]:  # type: ignore[name-defined]
    rnd = Random(64)
    for i in range(500):
        n = rnd.randint(5, 6)
        guards: list[Row] = []
        for _ in range(rnd.randint(6, 9)):
            places = rnd.sample(range(n), rnd.randint(2, 3))
            guards.append(([rnd.choice([-3, -2, -1, 1, 2, 3]) if x in places else 0 for x in range(n)], rnd.randint(-6, 6)))
        yield m44.Request(f"T:{i}", n, guards)


class Link(NamedTuple):
    needed: int
    magnitude: int
    left: list[object]

    def rows(self, limit: int) -> list[Row] | None:
        return None if self.needed > limit or any(isinstance(q, m44.Pair) for q in self.left) else self.left  # type: ignore[return-value]


def link(rows: list[Row], i: int, limit: int) -> Link:
    low, up = (sum(s * cs[i] > 0 for cs, _ in rows) for s in (-1, 1))
    needed = len(rows) - low + low * up
    return Link(needed, *m44.needs(rows, i)) if needed <= limit else Link(needed, 0, [])


def digits(rows: Iterable[Row]) -> int:
    return max((abs(x).bit_length() for cs, k in rows for x in [*cs, k]), default=0)


class Run(NamedTuple):
    complete: bool
    peak: int
    kept: Point
    out: int
    text: str
    found: str


def least(rows: list[Row], i: int, y: Point) -> int:
    low = [(-cs[i], m44.total((cs[:i] + cs[i + 1:], k), y)) for cs, k in rows if cs[i] < 0]
    return int(max([0, *(-(-v // c) for c, v in low)]))


def ups(d: int, q: object, y: Point) -> bool:
    if isinstance(q, m44.Pair):
        return bool(-(-m44.total(q.lower, y) // d) * d + m44.total(q.upper, y) <= 0)
    return bool(m44.total(q, y) <= 0)


def show(q: object) -> str:
    return f"p{m44.show(q.lower)}|{m44.show(q.upper)}" if isinstance(q, m44.Pair) else f"r{m44.show(q)}"


def again(guards: list[Row], n: int, order: Point, clean: Clean, limit: int, side: int) -> Run:
    rows, names = guards, list(range(n))
    links: list[tuple[list[Row], int]] = []
    left: list[object] | None = None
    d, peak = 1, 0
    for x in order:
        cleaned = clean(rows)
        peak = max(peak, digits(rows), digits(cleaned))
        i = names.index(x)
        step = link(cleaned, i, limit)
        if step.needed > limit:
            left = list(cleaned)
            break
        links.append((cleaned, i))
        names.remove(x)
        next_ = step.rows(limit)
        if next_ is None:
            d, left = step.magnitude, step.left
            break
        rows = next_
    complete = left is None
    residual = left is not None and any(isinstance(q, m44.Pair) for q in left)
    if left is None:
        left = list(clean(rows))
        peak = max(peak, digits(rows), digits(clean(rows)))
    found = []
    for y in product(range(side), repeat=len(names)):
        if all(ups(d, q, y) for q in left):
            z: Point = y
            for before, i in reversed(links):
                z = (*z[:i], least(before, i, z), *z[i:])
            assert all(m44.total(r, z) <= 0 for r in guards) and tuple(z[x] for x in names) == y, (order, z)
            found.append(",".join(map(str, z)))
        else:
            found.append("-")
    text = ";".join([*([str(d)] if residual else []), *map(show, left)])
    return Run(complete, peak, tuple(names), len(left), text, ";".join(found))


class Choice(NamedTuple):
    found: str
    used: int
    order: Point
    complete: bool


def choose(guards: list[Row], n: int, clean: Clean, policy: str, reach: str, limit: int) -> Choice:
    used = 0
    score = POLICIES[policy]

    def search(names: list[int], hidden: list[int], rows: list[Row]) -> tuple[bool, list[int]]:
        nonlocal used
        if not hidden:
            return True, []
        cleaned = clean(rows)

        def look(x: int) -> list[Row] | None:
            nonlocal used
            used += 1
            return link(cleaned, names.index(x), limit).rows(limit)
        cands: Iterable[tuple[int, list[Row] | None]] = ((x, look(x)) for x in hidden)
        if score:
            ready = [(x, r) for x, r in cands if r is not None]
            ready.sort(key=lambda c: score(clean(c[1])))
            cands = iter(ready)
        best: list[int] = []
        for x, next_ in cands:
            if next_ is None:
                continue
            done, xs = search([y for y in names if y != x], [y for y in hidden if y != x], next_)
            if done:
                return True, [x, *xs]
            best = [x, *xs] if len(xs) + 1 > len(best) else best
            if reach == "one":
                break
        return False, best
    done, xs = search(list(range(n)), list(range(1, n)), guards)
    assert used <= LINKS
    return Choice("all" if done else "dead", used, (*xs, *(x for x in range(1, n) if x not in xs)), done)


class Seen(NamedTuple):
    runs: dict[tuple[str, Point], Run]
    choices: dict[tuple[str, str, str], Choice]


def visible(r: m44.Request, kept: Point, side: int, box: int) -> dict[Point, bool]:  # type: ignore[name-defined]
    """For the points of the kept unknowns, whether hidden numbers below `box` complete them."""
    gone = [x for x in range(r.unknowns) if x not in kept]
    out = {}
    for y in product(range(side), repeat=len(kept)):
        at = dict(zip(kept, y, strict=True))
        out[y] = any(all(m44.total(g, tuple({**at, **dict(zip(gone, t, strict=True))}[x] for x in range(r.unknowns))) <= 0 for g in r.guards)
                     for t in product(range(box), repeat=len(gone)))
    return out


def check(r: m44.Request, lines: Iterator[str], limit: int, side: int, box: int) -> Seen:  # type: ignore[name-defined]
    runs: dict[tuple[str, Point], Run] = {}
    choices: dict[tuple[str, str, str], Choice] = {}
    orders = list(permutations(range(1, r.unknowns)))
    relation: dict[Point, list[bool]] = {}
    for way, clean in WAYS.items():
        for order in orders:
            run = runs[way, order] = again(r.guards, r.unknowns, order, clean, limit, side)
            expected = ["order", r.name, way, ",".join(map(str, order)), str(int(run.complete)), str(run.peak), ",".join(map(str, run.kept)), run.text, run.found]
            line = next(lines).split("\t")
            assert line == expected, (line, expected)
            # Only runs that keep the same unknowns are compared.
            holds = [x != "-" for x in run.found.split(";")]
            assert relation.setdefault(run.kept, holds) == holds, (r.name, way, order)
        for policy in POLICIES:
            for reach in ("one", "all"):
                c = choices[way, policy, reach] = choose(r.guards, r.unknowns, clean, policy, reach, limit)
                expected = ["choice", r.name, way, policy, reach, c.found, str(c.used), ",".join(map(str, c.order)), str(int(c.complete))]
                line = next(lines).split("\t")
                assert line == expected, (line, expected)
                assert c.complete == runs[way, c.order].complete
                assert reach == "one" or c.complete == any(runs[way, o].complete for o in orders), (r.name, way, policy)
    for kept, holds in relation.items():
        for (_, there), h in zip(visible(r, kept, side, box).items(), holds, strict=True):
            assert h or not there, (r.name, kept)
    return Seen(runs, choices)


def spread(xs: list[int]) -> str:
    ys = sorted(xs)
    return f"median {ys[len(ys) // 2]}, 95% {ys[len(ys) * 95 // 100]}, most {ys[-1]}" if ys else "none"


def show_set(title: str, sets: list[Seen]) -> None:
    keys = [(s, o) for s in sets for way, o in s.runs if way == "asis"]
    print(f"  {title}: {len(sets)} requests, {len(keys)} orders")
    for way in WAYS:
        per = [[run.complete for (w, _), run in s.runs.items() if w == way] for s in sets]
        print(f"    {way}: complete in some order {sum(map(any, per))}, in the written order {sum(p[0] for p in per)}, in every order {sum(map(all, per))}; orders {sum(map(sum, per))}")
    for a in WAYS:
        for b in WAYS:
            n = sum(s.runs[a, o].complete and not s.runs[b, o].complete for s, o in keys)
            if n:
                m = sum(any(s.runs[a, o].complete for w, o in s.runs if w == a) and not any(s.runs[b, o].complete for w, o in s.runs if w == b) for s in sets)
                print(f"    complete with {a} and not with {b}: {n} orders, {m} requests in all their orders")
    common = [(s, o) for s, o in keys if all(s.runs[way, o].complete for way in WAYS)]
    print(f"    the {len(common)} orders that all ways complete:")
    for way in WAYS:
        print(f"      {way}: peak in digits {spread([s.runs[way, o].peak for s, o in common])}; rows at the end {spread([s.runs[way, o].out for s, o in common])}")
    for way in WAYS:
        print(f"    choices with {way}:")
        for reach in ("one", "all"):
            for policy in POLICIES:
                cs = [s.choices[way, policy, reach] for s in sets]
                missed = sum(any(run.complete for (w, _), run in s.runs.items() if w == way) and not c.complete for s, c in zip(sets, cs, strict=True))
                peaks = [s.runs[way, c.order].peak for s, c in zip(sets, cs, strict=True) if all(s.choices[way, p, reach].complete for p in POLICIES)]
                print(f"      {policy}, {reach}: complete {sum(c.complete for c in cs)}, missed {missed}; links {sum(c.used for c in cs)} ({spread([c.used for c in cs])}); "
                      f"peak where all three complete ({len(peaks)}): {spread(peaks)}, sum {sum(peaks)}")


def main() -> None:
    out = Path(sys.argv[2])
    all_ = requests()
    if sys.argv[1] == "cases":
        for name, rs in all_.items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    limit = int(sys.argv[3])
    count: Counter[str] = Counter()
    for name, rs in all_.items():
        lines = iter((out / f"{name}.out").read_text().splitlines())
        seen = {r.name: check(r, lines, limit, *SIDES[name]) for r in rs}
        assert next(lines, None) is None
        for s in seen.values():
            count["paths"] += len(s.runs)
            count["choices"] += len(s.choices)
        print(f"{name}:")
        if name != "known":
            show_set("made", list(seen.values()))
        else:
            asked = [(r, kind) for r, kinds in m44.known().values() for kind in kinds]
            unbounded = [r for r, kind in asked if kind == "unbounded"]
            mixed = [r for r in unbounded if all(len({abs(cs[i]) for cs, _ in r.guards} - {0}) > 1 for i in range(1, r.unknowns))]
            show_set("the 45 requests without a bound", [seen[r.name] for r in unbounded])
            show_set("of these, no column of one magnitude", [seen[r.name] for r in mixed])
        for r in rs:
            s = seen[r.name]
            for way in ("asis", "around"):
                if s.choices[way, "written", "one"].complete and not any(s.choices[way, p, "one"].complete for p in ("rows", "bits")):
                    count[f"cheap {name} {way}"] += 1
                    if count[f"cheap {name} {way}"] <= 3:
                        print(f"  a cheaper first step that leads nowhere ({way}): {r.line().strip()}")
    print(dict(count), "all agree")


if __name__ == "__main__":
    main()
