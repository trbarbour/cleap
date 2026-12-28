#!/usr/bin/env python3
"""Step REP132: does the new condition settle the environments with five runs that step REP122 leaves open?

`Settles` (Cleap/Bridge/REP132Settle.lean): all runs of `x2` show one value. Whatever tree with fewer ends goes on where
one piece ends at the start, some pair of weights refutes it in each case that is left. This program shares no code
with Lean. It takes the list of environments from `scripts/rep122/cover.py`.

A failed search for weights is no counterexample. `OPEN` says only that this condition doesn't settle an environment.
"""

import importlib.util
import itertools
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from types import ModuleType
from typing import Union

# A tree of choices whose leaves are the values of the two fields, or the trees that ends show.
Shown = Union[bool, tuple["Shown", "Shown"]]
# Ends that show a tree together: their ways, and what each of them shows.
Cover = tuple[tuple[str, Shown], ...]
Pair = tuple[int, int]
Vector = tuple[int, int, int]


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


cover = load("rep122", "cover")


@lru_cache(maxsize=None)
def ways(tree: Shown) -> tuple[str, ...]:
    if isinstance(tree, bool):
        return ("",)
    return tuple(str(side) + way for side in (0, 1) for way in ways(tree[side]))


def weight(paths: tuple[str, ...], p: Pair) -> int:
    return sum(p[0] ** way.count("0") * p[1] ** way.count("1") for way in paths)


def covers(tree: Shown, left: frozenset[Shown]) -> list[Cover]:
    """All ways to show the tree with ends that know `x2`. Each shows what a run of `x2` leaves, or knows both."""
    found: list[Cover] = [(("", tree),)] if tree in left or isinstance(tree, bool) else []
    if not isinstance(tree, bool):
        for a, b in itertools.product(covers(tree[0], left), covers(tree[1], left)):
            found.append(tuple(("0" + way, t) for way, t in a) + tuple(("1" + way, t) for way, t in b))
    return found


def cross(a: Vector, b: Vector) -> Vector:
    return a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]


def factors(k: int, b: int, d: int, e: int) -> list[Vector]:
    """One vector for each unknown: its factor in each of the three equations.

    The unknowns are the own runs without `x1` of the two pieces that don't end at the start, and those that do."""
    f, g = (k - b, b - e, b - k), (b - d, k - b, k - b)
    return [f, g, (f[0] + 1 - k, f[1], f[2] + k - d), (g[0], g[1] + 1 - k, g[2] + e - k)]


def twin(k: int, b: int, d: int, e: int) -> bool:
    """Both pieces end at the start: a sum of the equations has no negative factor."""
    columns = factors(k, b, d, e)
    for x, y in itertools.permutations(columns, 2):
        m = cross(x, y)
        sums = [sum(i * j for i, j in zip(m, column)) for column in columns]
        if min(sums) >= 0 and max(sums[2:]) > 0:
            return True
    return False


def lone(k: int, b: int, d: int) -> bool:
    """Only one piece ends at the start: the same without the second equation and the fourth unknown."""
    columns = [(c[0], c[2]) for c in factors(k, b, d, k)[:3]]
    for x, sign in itertools.product(columns, (1, -1)):
        sums = [sign * (x[1] * c[0] - x[0] * c[1]) for c in columns]
        if min(sums) >= 0 and sums[2] > 0:
            return True
    return False


def polynomial(paths: tuple[str, ...], side: str) -> list[int]:
    """How many of the ways go to this side so many times. This is their weight, if the side has an unknown weight."""
    times = Counter(way.count(side) for way in paths)
    return [times[n] for n in range(12)]


def minus(p: list[int], q: list[int]) -> list[int]:
    return [a - b for a, b in zip(p, q)]


def times(p: list[int], q: list[int]) -> list[int]:
    found = [0] * (len(p) + len(q))
    for (i, a), (j, b) in itertools.product(enumerate(p), enumerate(q)):
        found[i + j] += a * b
    return found


def low(runs: tuple[str, ...], start: tuple[str, ...], ends: tuple[str, ...]) -> bool:
    """Only one piece ends at the start, and one side of each choice weighs almost nothing."""
    for side in "01":
        k, b, d = (polynomial(ways, side) for ways in (runs, start, ends))
        kappa, u, delta = minus(k, d), minus(b, k), minus(d, [1] + [0] * 11)
        if min(kappa + u + delta) < 0 or not any(u):
            continue
        # Lists are compared by their first coefficient that differs, which is the lowest one.
        if times(delta, u) < times(kappa, [i + j for i, j in zip(kappa, u)]):
            return True
    return False


def settles(runs: list[tuple[str, Shown]], start: Shown, pairs: list[Pair]) -> bool:
    """The condition `Settles` for one value, except `Fair`, which holds for shared draws."""
    left = frozenset(rest for _, rest in runs)
    each = range(len(pairs))
    ks = [weight(tuple(way for way, _ in runs), p) for p in pairs]
    bs = [weight(ways(start), p) for p in pairs]
    if any(k >= b for k, b in zip(ks, bs)) or len(runs) >= len(ways(start)):
        return False

    def size(c: Cover) -> list[int]:
        return [weight(tuple(way for way, _ in c), p) for p in pairs]

    onward = [(c, size(c)) for c in covers(start, left) if len(c) >= 2]
    halts = [([weight(ways(q), p) for p in pairs], size(c)) for q in left for c in covers(q, left) if len(c) >= 2]

    def bars(d: list[int], halt: tuple[list[int], list[int]]) -> bool:
        return any((bs[i] - 1) * (halt[0][i] - halt[1][i]) < (halt[0][i] - 1) * (bs[i] - d[i]) for i in each)

    def barred(c: Cover, d: list[int]) -> bool:
        if not all(bars(d, h) for h in halts):
            return False
        ends = tuple(way for way, _ in c)
        if not any(lone(ks[i], bs[i], d[i]) for i in each) and not low(tuple(way for way, _ in runs), ways(start), ends):
            return False
        if halts and not any(d[i] < ks[i] for i in each):
            return False
        for c2, e in onward:
            if not any(d[i] < ks[i] <= e[i] for i in each) and not all(bars(e, h) for h in halts):
                return False
            alike = c == c2 and any(not isinstance(q, bool) and len(ways(q)) != len(c) for _, q in c)
            if not alike and not any(twin(ks[i], bs[i], d[i], e[i]) for i in each):
                return False
        return True

    return all(barred(c, d) for c, d in onward if len(c) < len(runs))


PAIRS: list[Pair] = [(1, 1), (1, 3), (2, 3), (3, 1)]


def main() -> None:
    found: Counter[str] = Counter()
    open_: list[str] = []
    for label, x1, x2 in cover.five():
        runs = [("".join(map(str, way)), rest) for way, _, rest in cover.runs_of(x1, x2)]
        if cover.by_113(x1, x2) or cover.full(x1, x2):
            found["settled by steps REP113 and REP122, without weights"] += 1
        elif len({value for _, value, _ in cover.runs_of(x1, x2)}) > 1:
            found["two values: OPEN"] += 1
        else:
            old = cover.scale(x1, x2, 12) is not None
            new = settles(runs, cover.both(x1, x2), PAIRS)
            found[f"one value: step REP122 {'yes' if old else 'no'}, this step {'yes' if new else 'no'}"] += 1
            if not old and not new:
                open_.append(label)
    for kind, n in sorted(found.items()):
        print(f"{n:6}  {kind}")
    for label in open_:
        print("        OPEN: " + label)


if __name__ == "__main__":
    main()
