#!/usr/bin/env python3
"""Step M69: the requests of the measurement, and the check of the runs of `m69`.

    measure.py cases DIR   writes DIR/*.in
    measure.py check DIR   checks each line of DIR/*.out again and prints the counts

  known, fresh, wide  the sets of step M44 (`scripts/m44/measure.py`), unchanged
  modulus  300 systems with 3 or 4 unknowns and 3 to 5 guards, where the coefficients of one hidden unknown are 0, 1, -1, p or -p with one p from 7 to 23 (P)

Only the systems are counted where no order takes all hidden unknowns out with rows only. The chains, the scores and the choices of the policies are made again
here. Each solution is put into the original guards. Where the answer is no, a search through hidden numbers below BOX finds no solution either, and no order says yes.

The sets, the limits (200 rows, 256 cases, values from 0 to 7) and the cost, which is cases plus steps, were fixed after a first look at the raw lines of `known`
and before anything was counted. What the original rows leave open was to be counted from the start. After the first counts I
added the number of all cases, and the comparison of the ends after one link."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Callable, Iterator
from itertools import combinations, permutations, product
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m44", HERE.parent / "m44/measure.py")
assert spec is not None and spec.loader is not None
m44: Any = importlib.util.module_from_spec(spec)
sys.modules["m44"] = m44
spec.loader.exec_module(m44)

Row = tuple[list[int], int]
Point = tuple[int, ...]
LIMIT, CASES, VALUES, BOX = 200, 256, 8, 9


class Score(NamedTuple):
    conditions: int
    modulus: int
    bits: int
    retained: int


KEYS: dict[str, Callable[[Score], tuple[int, ...]]] = {
    "written": lambda s: (),
    "conditions": lambda s: (s.conditions, s.bits, s.retained),
    "bits": lambda s: (s.bits, s.conditions, s.retained),
    "retained": lambda s: (s.retained, s.conditions, s.bits),
    "modulus": lambda s: (s.modulus, s.conditions, s.bits),
}


def modulus() -> Iterator[Any]:
    raw = m44.draws(69)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(300):
        n, m, p = rnd(3, 4), rnd(3, 5), (7, 11, 13, 17, 19, 23)[rnd(0, 5)]
        big = rnd(1, n - 1)
        yield m44.Request(f"P:{i}", n, [([(0, 1, -1, p, -p)[rnd(0, 4)] if j == big else rnd(-3, 3) for j in range(n)], rnd(-6, 6)) for _ in range(m)])


def requests() -> dict[str, list[Any]]:
    return {**m44.requests(), "modulus": list(modulus())}


def parts(q: Any) -> list[Row]:
    return [q.lower, q.upper] if isinstance(q, m44.Pair) else [q]


def score(size: int, d: int, qs: list[Any]) -> Score:
    rows = [r for q in qs for r in parts(q)]
    conditions = sum(isinstance(q, m44.Pair) for q in qs)
    top = max([0, *(abs(c) for cs, k in rows for c in (*cs, k))])
    return Score(conditions, d if conditions else 1, top.bit_length(), sum(any(cs[j] for cs, _ in rows) for j in range(size)))


def needed(rows: list[Row], i: int) -> int:
    low, up = (sum(s * cs[i] > 0 for cs, _ in rows) for s in (-1, 1))
    return len(rows) - low + low * up


def follow(n: int, rows: list[Row], order: Point) -> tuple[Point, str, Score]:
    """Step M53's chain: what is out, the end and the score of what is left."""
    names = list(range(n))
    taken: list[int] = []
    for x in order:
        i = names.index(x)
        if needed(rows, i) > LIMIT:
            return tuple(taken), "wide", score(len(names), 1, rows)
        d, qs = m44.needs(rows, i)
        names.remove(x)
        taken.append(x)
        if any(isinstance(q, m44.Pair) for q in qs):
            return tuple(taken), "residual", score(len(names), d, qs)
        rows = qs
    return tuple(taken), "complete", score(len(names), 1, rows)


def plan(n: int, rows: list[Row], key: Callable[[Score], tuple[int, ...]]) -> Point:
    names, hidden = list(range(n)), list(range(1, n))
    taken: list[int] = []
    while hidden:
        cands = []
        for x in hidden:
            i = names.index(x)
            if needed(rows, i) <= LIMIT:
                d, qs = m44.needs(rows, i)
                cands.append((x, qs, key(score(len(names) - 1, d, qs))))
        if not cands:
            break
        x, qs, _ = min(cands, key=lambda c: c[2])
        taken.append(x)
        names.remove(x)
        hidden.remove(x)
        if any(isinstance(q, m44.Pair) for q in qs):
            break
        rows = qs
    return tuple(taken)


class End(NamedTuple):
    taken: Point
    kind: str
    score: Score
    letters: str
    cases: list[int]
    steps: list[int]
    every: int

    @property
    def missed(self) -> int:
        return sum(c not in "yn" for c in self.letters)

    @property
    def cost(self) -> int:
        return sum(self.cases) + sum(self.steps)

    @property
    def rank(self) -> tuple[int, int]:
        return self.missed, self.cost


class System(NamedTuple):
    ends: dict[Point, End]
    policies: dict[str, Point]


def numbers(s: str) -> Point:
    return tuple(map(int, s.split(","))) if s else ()


def solves(guards: list[Row], z: Point) -> bool:
    return all(m44.total(g, z) <= 0 for g in guards)


def read(r: Any, lines: list[list[str]]) -> System | None:
    orders = [follow(r.unknowns, r.guards, order) for order in permutations(range(1, r.unknowns))]
    if any(kind == "complete" for _, kind, _ in orders):
        assert lines == [["C", r.name]]
        return None
    want = dict((t, (k, s)) for t, k, s in [follow(r.unknowns, r.guards, ()), *orders])
    ends: dict[Point, End] = {}
    policies: dict[str, Point] = {}
    for tag, _, *f in lines:
        if tag == "P":
            policies[f[0]] = numbers(f[1])
            assert policies[f[0]] == plan(r.unknowns, r.guards, KEYS[f[0]])
            continue
        e = End(numbers(f[0]), f[1], Score(*numbers(f[2])), f[3], list(numbers(f[4])), list(numbers(f[5])), 0)
        e = e._replace(every=e.score.modulus ** (r.unknowns - len(e.taken) - 1))
        assert want[e.taken] == (e.kind, e.score), (r.name, e)
        assert len(e.letters) == VALUES and max(e.cases) <= CASES and set(e.letters) <= set("yncwol")
        for m, (letter, text) in enumerate(zip(e.letters, f[6].split(";"), strict=True)):
            z = numbers(text)
            assert bool(z) == (letter == "y")
            assert not z or (len(z) == r.unknowns and min(z) >= 0 and z[0] == m and solves(r.guards, z)), (r.name, z)
        ends[e.taken] = e
    assert set(ends) == set(want) and list(policies) == list(KEYS)
    for m in range(VALUES):
        said = {e.letters[m] for e in ends.values()} & {"y", "n"}
        assert len(said) < 2, (r.name, m)
        assert said != {"n"} or not any(solves(r.guards, (m, *t)) for t in product(range(BOX), repeat=r.unknowns - 1))
    return System(ends, policies)


def table(title: str, systems: list[System]) -> None:
    print(f"\n== {title}: {len(systems)} systems without a complete order, {sum(len(s.ends) - 1 for s in systems)} ends, {len(systems) * VALUES} questions")
    several = [s for s in systems if len(s.ends) > 2]
    ways: dict[str, Callable[[System], End]] = {
        "original rows": lambda s: s.ends[()],
        **{p: (lambda s, p=p: s.ends[s.policies[p]]) for p in KEYS},  # type: ignore[misc]
        "best end": lambda s: min((e for t, e in s.ends.items() if t), key=lambda e: e.rank),
        "worst end": lambda s: max((e for t, e in s.ends.items() if t), key=lambda e: e.rank),
    }
    written = ways["written"]
    for name, way in ways.items():
        es = [way(s) for s in systems]
        stops = Counter(c for e in es for c in e.letters if c not in "yn")
        costs = sorted(e.cost for e in es)
        best = sum(way(s).rank == ways["best end"](s).rank for s in several)
        gain = sum(a in "yn" and b not in "yn" for s in systems for a, b in zip(way(s).letters, written(s).letters, strict=True))
        loss = sum(a not in "yn" and b in "yn" for s in systems for a, b in zip(way(s).letters, written(s).letters, strict=True))
        open_ = [(s, m) for s in systems for m, c in enumerate(s.ends[()].letters) if c not in "yn"]
        print(f"  {name:13} no answer {sum(stops.values())} {dict(sorted(stops.items()))}; cost {sum(costs)}, median {costs[len(costs) // 2]}, 95% {costs[len(costs) * 95 // 100]}, "
              f"most {costs[-1]}; as good as the best {best} of {len(several)}; against written +{gain} -{loss}; "
              f"of the {len(open_)} open in the original rows {sum(way(s).letters[m] in 'yn' for s, m in open_)}")
    both = [s for s in systems if all(way(s).missed == 0 for way in ways.values())]
    print(f"  where every way answers everything, {len(both)} systems, cost: " + ", ".join(f"{name} {sum(way(s).cost for s in both)}" for name, way in ways.items()))
    keys: dict[str, Callable[[End], tuple[int, ...]]] = {
        **{f: (lambda e, f=f: (getattr(e.score, f),)) for f in Score._fields},  # type: ignore[misc]
        **{f"policy {k}": (lambda e, k=k: KEYS[k](e.score)) for k in KEYS if k != "written"},  # type: ignore[misc]
        "all cases": lambda e: (e.every,),
    }
    for where, only in (("all ends", False), ("ends after one link", True)):
        print(f"  the cheaper one of two {where}, right, wrong, equal: " + "; ".join(f"{name} {show(compare(several, key, only))}" for name, key in keys.items()))


def show(xs: tuple[int, int, int]) -> str:
    return f"{xs[0]}, {xs[1]}, {xs[2]} ({100 * xs[0] / max(1, xs[0] + xs[1]):.0f}%)"


def compare(systems: list[System], key: Callable[[End], tuple[int, ...]], one: bool) -> tuple[int, int, int]:
    right = wrong = equal = 0
    for s in systems:
        for a, b in combinations([e for t, e in s.ends.items() if len(t) == 1 or t and not one], 2):
            if a.rank != b.rank:
                ka, kb = key(a), key(b)
                equal += ka == kb
                right += ka != kb and (ka < kb) == (a.rank < b.rank)
                wrong += ka != kb and (ka < kb) != (a.rank < b.rank)
    return right, wrong, equal


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    ends = 0
    for name, rs in requests().items():
        by: dict[str, list[list[str]]] = {}
        for line in (out / f"{name}.out").read_text().splitlines():
            fields = line.split("\t")
            by.setdefault(fields[1], []).append(fields)
        assert list(by) == [r.name for r in rs]
        systems = [s for r in rs if (s := read(r, by[r.name])) is not None]
        ends += sum(len(s.ends) for s in systems)
        table(f"{name}, {len(rs)} systems", systems)
    print(f"\n{ends} ends agree")


if __name__ == "__main__":
    main()
