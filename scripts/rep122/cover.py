#!/usr/bin/env python3
"""Step REP122: do the two new conditions settle the environments that step REP113 leaves? It shares no code with Lean.

`Full` (Cleap/Bridge/REP122Tiles.lean): however ends after `x2` show together what the start shows, they are for each
value at least as many as the runs of `x2`. `Weighed` (Cleap/Bridge/REP122Runs.lean): all runs show one value, and with
a weight for each side of a choice, ends that are too few are also light, and light ends often show a chosen tree.

The first table is about the 244 of the 1,161 environments of `scripts/rep103/narrow.py` that step REP113 leaves open.
The second one goes on to five runs of `x2`, each with draws of its own (`--five`).
"""

import importlib.util
import itertools
import sys
from collections import Counter
from pathlib import Path
from types import ModuleType
from typing import Iterator, Optional, Union

# As in narrow.py: a value, or a choice at a place with its two sides.
Tree = Union[bool, tuple[int, "Tree", "Tree"]]
Shown = Union[bool, tuple["Shown", "Shown"]]
Ends = tuple[int, int]
Load = tuple[int, int, int]
Scale = tuple[int, int, int]


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


narrow = load("rep103", "narrow")


def settle(field: Tree, coin: int, side: int) -> Tree:
    result: Tree = narrow.settle(field, coin, side)
    return result


def both(x1: Tree, x2: Tree) -> Shown:
    result: Shown = narrow.both(x1, x2)
    return result


def runs_of(x1: Tree, x2: Tree) -> list[tuple[tuple[int, ...], bool, Shown]]:
    """Each run of `x2`: its sides, its value, and what it leaves."""
    if isinstance(x2, bool):
        return [((), x2, both(x1, x2))]
    return [((side, *way), value, rest) for side in (0, 1)
            for way, value, rest in runs_of(settle(x1, x2[0], side), settle(x2, x2[0], side))]


def fits(tree: Shown, left: set[Shown], value: bool) -> set[int]:
    """The numbers of ends that all know `value` and show the tree together."""
    found = {1} if tree in left or tree is value else set()
    if not isinstance(tree, bool):
        found |= {a + b for a in fits(tree[0], left, value) for b in fits(tree[1], left, value)}
    return found


def parts(x2: Tree) -> Iterator[Tree]:
    yield x2
    if not isinstance(x2, bool):
        for side in (0, 1):
            yield from parts(settle(x2, x2[0], side))


def behind(tree: Shown, x2: Tree, left: dict[bool, set[Shown]]) -> set[Ends]:
    """The numbers of ends for each value, if they lie behind this part of `x2`."""
    if isinstance(x2, bool):
        return {(0, n) if x2 else (n, 0) for n in fits(tree, left[x2], x2)}
    if isinstance(tree, bool):
        return set()
    a, b = (behind(tree[side], settle(x2, x2[0], side), left) for side in (0, 1))
    return {(m[0] + n[0], m[1] + n[1]) for m in a for n in b}


def full(x1: Tree, x2: Tree) -> bool:
    runs, start = runs_of(x1, x2), both(x1, x2)
    left = {v: {rest for _, value, rest in runs if value is v} for v in (False, True)}
    need = [sum(value is v for _, value, _ in runs) for v in (False, True)]
    found = {(n, 0) for n in fits(start, left[False], False)} | {(0, n) for n in fits(start, left[True], True)}
    for part in parts(x2):
        found |= behind(start, part, left)
    return all(a >= need[0] and b >= need[1] for a, b in found if a + b >= 2)


def loads(tree: Shown, left: set[Shown], value: bool, x: int, y: int, chosen: Shown) -> set[Load]:
    """The ends that show the tree: their number, their weight, and the weight of those that show the chosen tree."""
    found = {(1, 1, int(tree == chosen))} if tree in left or tree is value else set()
    if not isinstance(tree, bool):
        a, b = (loads(half, left, value, x, y, chosen) for half in tree)
        found |= {(m[0] + n[0], x * m[1] + y * n[1], x * m[2] + y * n[2]) for m in a for n in b}
    return found


def weighed(x1: Tree, x2: Tree, x: int, y: int, chosen: Shown) -> bool:
    """The condition of `Weighed` for one value, except `Fair`, which holds for shared draws."""
    runs = runs_of(x1, x2)
    weight = [(x ** way.count(0) * y ** way.count(1), rest) for way, _, rest in runs]
    whole, some = sum(k for k, _ in weight), sum(k for k, rest in weight if rest == chosen)
    left = {rest for _, _, rest in runs}
    ends = [a for a in loads(both(x1, x2), left, runs[0][1], x, y, chosen) if a[0] >= 2]
    return (not isinstance(chosen, bool) and some > 0
            and all(w < whole for n, w, _ in ends if n < len(runs))
            and all(some * (whole - 1) <= (whole - w) * k for _, w, k in ends if w < whole))


def scale(x1: Tree, x2: Tree, largest: int) -> Optional[Scale]:
    """The smallest weights that do, and the number of a run that leaves the chosen tree."""
    lefts = [rest for _, _, rest in runs_of(x1, x2)]
    pairs = sorted(itertools.product(range(1, largest + 1), repeat=2), key=lambda p: (max(p), p))
    for (x, y), (i, rest) in itertools.product(pairs, enumerate(lefts)):
        if rest not in lefts[:i] and weighed(x1, x2, x, y, rest):
            return x, y, i
    return None


def by_113(x1: Tree, x2: Tree) -> bool:
    """One of the kinds of step REP113."""
    def before(x1: Tree, x2: Tree) -> Shown:
        if isinstance(x2, bool):
            return known(x1, x2)
        return before(settle(x1, x2[0], 0), settle(x2, x2[0], 0)), before(settle(x1, x2[0], 1), settle(x2, x2[0], 1))

    def known(x1: Tree, value: bool) -> Shown:
        return value if isinstance(x1, bool) else (known(x1[1], value), known(x1[2], value))

    n = [sum(value is v for _, value, _ in runs_of(x1, x2)) for v in (False, True)]
    if sum(n) <= 3 or max(n) <= 2:
        return True
    return min(n) > 0 and both(x1, x2) == before(x1, x2)


def five() -> Iterator[tuple[str, Tree, Tree]]:
    """Five runs of `x2`, each choice a draw of its own. At most two further choices after each run, four in all."""
    coins = itertools.count()

    def shapes(n: int) -> list[object]:
        if n == 1:
            return [None]
        return [(next(coins), a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n - k)]

    for number, shape in enumerate(shapes(5)):
        for values in itertools.product((False, True), repeat=5):
            for more in itertools.product((0, 1, 2), repeat=5):
                even = all(len({m for m, v in zip(more, values) if v == w}) <= 1 for w in (False, True))
                if values[0] or even or sum(more) > 4:
                    continue
                own = itertools.count(1000)
                rests: list[Tree] = []
                for m in more:
                    rest: Tree = False
                    for _ in range(m):
                        rest = (next(own), False, rest)
                    rests.append(rest)
                label = f"shape {number}; values {values}; further choices of x1 {more}"
                yield label, narrow.fill(shape, iter(rests)), narrow.fill(shape, iter(values))


def table(environments: Iterator[tuple[str, Tree, Tree]], largest: int) -> Counter[str]:
    found: Counter[str] = Counter()
    open_: list[str] = []
    for label, x1, x2 in environments:
        one = len({value for _, value, _ in runs_of(x1, x2)}) == 1
        kind = "one value" if one else "two values"
        if by_113(x1, x2):
            found["settled by step REP113"] += 1
        elif full(x1, x2):
            found[f"{kind}: never too few ends"] += 1
        elif one and scale(x1, x2, largest) is not None:
            found[f"{kind}: weights up to {largest}"] += 1
        else:
            found[f"{kind}: OPEN"] += 1
            open_.append(label)
    for kind, n in sorted(found.items()):
        print(f"{n:6}  {kind}")
    for label in open_[:6]:
        print("        open: " + label)
    return found


def main() -> None:
    print("The environments of step REP103, three or four runs:")
    found = table(narrow.environments(), 6)
    assert found == Counter({"settled by step REP113": 917, "one value: never too few ends": 93,
                             "two values: never too few ends": 94, "one value: weights up to 6": 57}), "REPORT-REP122"
    if "--five" in sys.argv[1:]:
        print("Five runs:")
        table(five(), 12)


if __name__ == "__main__":
    main()
