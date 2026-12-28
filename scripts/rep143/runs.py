#!/usr/bin/env python3
"""Step REP143: which environments with six runs of `x2`, all with one value, do the nine tests settle?

    python3 scripts/rep143/runs.py                      the table, some minutes on four cores
    python3 scripts/rep143/runs.py --open                also the environments that are left
    python3 scripts/rep143/runs.py --certificates FILE   a line for each settled environment, for Kernel.lean

The limits are those of step REP122's five runs: each choice is a draw of its own, `x1` has at most two further choices
after each run and four in all. The conditions are those of steps REP113, REP122 and REP132, as `scripts/rep122/cover.py`
and `scripts/rep132/settle.py` have them. Only the weights are new: all pairs up to 30, where step REP132 has four pairs.

`OPEN` says only that the theorem doesn't settle an environment. A failed search for weights is no counterexample.
"""

import argparse
import importlib.util
import itertools
import multiprocessing
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import Iterator, Literal, Optional, Union

Tree = Union[bool, tuple[int, "Tree", "Tree"]]
Shown = Union[bool, tuple["Shown", "Shown"]]
Pair = tuple[int, int]
# The number of the form of `x2`, and how many further choices of `x1` follow each run.
Label = tuple[int, tuple[int, ...]]
Kind = Literal["free", "weights", "older weights", "open"]
# With the numbers for Kernel.lean: pairs of weights, or a pair and the number of a run for step REP122's condition.
Settled = tuple[Label, Kind, tuple[int, ...]]


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


settle = load("rep132", "settle")
cover = settle.cover


def environments(runs: int) -> Iterator[tuple[Label, Tree, Tree]]:
    """As `five` of step REP122, for any number of runs and one value. If `x1` waits equally long after each run, step
    REP103 settles the environment, and it is left out as there."""
    coins = itertools.count()

    def shapes(n: int) -> list[object]:
        if n == 1:
            return [None]
        return [(next(coins), a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n - k)]

    for number, shape in enumerate(shapes(runs)):
        for more in itertools.product((0, 1, 2), repeat=runs):
            if len(set(more)) == 1 or sum(more) > 4:
                continue
            own = itertools.count(1000)
            rests: list[Tree] = []
            for m in more:
                rest: Tree = False
                for _ in range(m):
                    rest = (next(own), False, rest)
                rests.append(rest)
            yield ((number, more), cover.narrow.fill(shape, iter(rests)),
                   cover.narrow.fill(shape, iter([False] * runs)))


def ways(x1: Tree, x2: Tree) -> list[tuple[str, Shown]]:
    return [("".join(map(str, way)), rest) for way, _, rest in cover.runs_of(x1, x2)]


LARGEST = 30
PAIRS: list[Pair] = sorted(((x, y) for x in range(1, LARGEST + 1) for y in range(1, LARGEST + 1)),
                          key=lambda p: (max(p), p))


def fewest(runs: list[tuple[str, Shown]], start: Shown) -> Optional[tuple[Pair, ...]]:
    """A short list of weights that settles the environment, if all of them together do. No shorter part of it does."""
    if not settle.settles(runs, start, PAIRS):
        return None
    for pair in PAIRS[:144]:
        if settle.settles(runs, start, [pair]):
            return (pair,)
    kept = list(PAIRS)
    step = len(kept) // 2
    while step:
        i = 0
        while i < len(kept):
            less = kept[:i] + kept[i + step:]
            if less and settle.settles(runs, start, less):
                kept = less
            else:
                i += step
        step //= 2
    return tuple(kept)


def job(env: tuple[Label, Tree, Tree]) -> Settled:
    label, x1, x2 = env
    if cover.by_113(x1, x2) or cover.full(x1, x2):
        return label, "free", ()
    found = fewest(ways(x1, x2), cover.both(x1, x2))
    if found is not None:
        return label, "weights", tuple(itertools.chain(*found))
    older = cover.scale(x1, x2, 12)
    return (label, "open", ()) if older is None else (label, "older weights", older)


# Weights below one, between one and two, and so on. The theorem has only whole weights.
PARTS = [Fraction(a, b) for a, b in ((1, 1000), (1, 30), (1, 10), (1, 5), (1, 3), (1, 2), (2, 3), (4, 5), (9, 10), (1, 1),
                                     (11, 10), (5, 4), (3, 2), (2, 1), (5, 2), (3, 1), (5, 1), (10, 1), (100, 1))]


def with_parts(env: tuple[Label, Tree, Tree]) -> bool:
    """Would the same condition hold with weights that aren't whole? No theorem says that this is enough."""
    _, x1, x2 = env
    runs, start = ways(x1, x2), cover.both(x1, x2)
    pairs = [p for p in itertools.product(PARTS, repeat=2)
             if settle.weight(tuple(way for way, _ in runs), p) < settle.weight(settle.ways(start), p)]
    result: bool = settle.settles(runs, start, pairs)
    return result


def table(runs: int) -> list[Settled]:
    with multiprocessing.Pool() as pool:
        return pool.map(job, environments(runs), chunksize=20)


def open_environments(runs: int) -> list[tuple[Label, Tree, Tree]]:
    left = {label for label, kind, _ in table(runs) if kind == "open"}
    return [env for env in environments(runs) if env[0] in left]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--certificates", type=Path)
    options = parser.parse_args()
    # The control: step REP132's two environments with five runs stay open with all these weights.
    five = [label for label, kind, _ in table(5) if kind == "open"]
    assert five == [(5, (0, 1, 2, 0, 1)), (8, (0, 1, 2, 0, 1))], "REPORT-REP132"
    found = table(6)
    envs = {env[0]: env for env in environments(6)}
    left = [label for label, kind, _ in found if kind == "open"]
    four = sum(settle.settles(ways(x1, x2), cover.both(x1, x2), settle.PAIRS)
               for label, x1, x2 in (envs[label] for label, kind, _ in found if kind == "weights"))
    kinds = Counter(kind for _, kind, _ in found)
    print(f"{len(found):6}  environments with six runs and one value")
    print(f"{kinds['free']:6}  settled by steps REP113 and REP122, without weights")
    print(f"{kinds['weights']:6}  settled by step REP132's theorem. Its four pairs of weights are enough for {four}")
    print(f"{kinds['older weights']:6}  settled by step REP122's weights only")
    print(f"{kinds['open']:6}  OPEN. With weights that aren't whole it would be "
          f"{sum(not with_parts(envs[label]) for label in left)}")
    sizes = Counter(len(numbers) // 2 for _, kind, numbers in found if kind == "weights")
    print("        pairs of weights in a list:", dict(sorted(sizes.items())))
    if options.open:
        for number, more in left:
            print(f"        OPEN: form {number}; further choices of x1 {more}")
    if options.certificates is not None:
        options.certificates.write_text("".join(
            " ".join(map(str, (label[0], *label[1], *numbers))) + "\n"
            for label, kind, numbers in found if kind != "open"))


if __name__ == "__main__":
    main()
