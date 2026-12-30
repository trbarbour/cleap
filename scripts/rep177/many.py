#!/usr/bin/env python3
"""Step REP177: do the trees that go on have too many ends for one piece?

    python3 scripts/rep177/many.py                 three to seven runs, a quarter of a minute
    python3 scripts/rep177/many.py --older         the environments that step REP165 leaves open, and what settles them
    python3 scripts/rep177/many.py --balance       ten runs: the counts are equal for all weights

This is the condition `Many` of Cleap/Bridge/REP177Crowd.lean, and it shares no code with Lean. The environments come
from `scripts/rep143/runs.py`, step REP165's condition from `scripts/rep165/ends.py`.

`OPEN` says only that the theorems don't settle an environment.
"""

import argparse
import functools
import importlib.util
import multiprocessing
import sys
from collections import Counter
from pathlib import Path
from types import ModuleType
from typing import Optional, Union


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


ends = load("rep165", "ends")
behind, runs, settle = ends.behind, ends.runs, ends.settle

# A tree of choices whose leaves are values, and what the ends of a tree show, by the way to each.
Shown = Union[bool, tuple["Shown", "Shown"]]
Ends = tuple[tuple[str, Shown], ...]
Env = tuple[tuple[int, tuple[int, ...]], object, object]
# The weights of the two sides of a choice.
Pair = tuple[int, int]
# How often each number of left and right sides comes.
Poly = Counter[tuple[int, int]]

UNIT: Pair = (1, 1)
PAIRS: tuple[Pair, ...] = (UNIT, (1, 2), (2, 1), (2, 2))


def weigh(ways: list[str], pair: Pair) -> int:
    return sum(pair[0] ** way.count("0") * pair[1] ** way.count("1") for way in ways)


def size(tree: Ends, pair: Pair) -> int:
    return weigh([way for way, _ in tree], pair)


def marks(tree: Ends, q: Shown, pair: Pair) -> int:
    return weigh([way for way, rest in tree if rest == q], pair)


def why_not(env: Env, pairs: tuple[Pair, ...]) -> Optional[str]:
    """What keeps the condition `Many` from holding, or `None` if it holds."""
    _, x1, x2 = env
    read: Ends = tuple(runs.ways(x1, x2))
    start = runs.cover.both(x1, x2)
    begin: list[str] = list(settle.ways(start))
    left = frozenset(rest for _, rest in read)
    k, b = len(read), len(begin)
    if not k < b:
        return "x1 has no more ways than x2 has runs"
    few_ones: list[Ends] = [c for c in settle.covers(start, left) if 2 <= len(c) < k and behind.held(c, dict(read))]
    onward: list[Ends] = few_ones + [c for c in settle.covers(start, left) if len(c) >= k]
    halts = [(len(settle.ways(rest)), len(c)) for rest in left for c in settle.covers(rest, left) if len(c) >= 2]
    usable = [p for p in pairs if size(read, p) < weigh(begin, p)]

    def refused(few: Ends, q: Shown) -> Optional[str]:
        """The condition `Packed` for one tree with too few ends."""
        n, kappa, c = len(few), marks(read, q, UNIT), marks(few, q, UNIT)
        rivals = {p: [marks(d, q, p) for d in few_ones if size(d, p) == size(few, p)] for p in usable}

        def alone(p: Pair) -> bool:
            whole, part = size(read, p), size(few, p)
            return all(marks(read, q, p) * (part - 1) < m * (whole - part) for m in rivals[p])

        def both(p: Pair, other: Ends) -> bool:
            whole, part, own = size(read, p), size(few, p), marks(read, q, p)
            return bool(settle.twin(whole, weigh(begin, p), part, size(other, p))) or (
                size(other, p) == part and len(other) < k
                and all(own * (whole - 1) < (m + own) * (whole - part) for m in rivals[p]))

        if not all(ends.barred(b, n, *halt) for halt in halts):
            return "a piece can end elsewhere"
        level = all(marks(d, q, UNIT) == c for d in few_ones if len(d) == n)
        if not (settle.lone(k, b, n) or level and c * b + kappa != c * n + kappa * b or any(map(alone, usable))):
            return "the counts allow one piece"
        for other in onward:
            m = len(other)
            if not (m >= k or all(ends.barred(b, m, *halt) for halt in halts)):
                return "the other piece can end elsewhere"
            if settle.twin(k, b, n, m) or any(both(p, other) for p in usable):
                continue
            if other == few and any(not isinstance(rest, bool) and len(settle.ways(rest)) != n for _, rest in few):
                continue
            if level and m == n and c * k + kappa != kappa * n + c * n and (
                    other == few and all(rest == q or isinstance(rest, bool) for _, rest in few)
                    or (n - 1) * (k - n) < max(ends.beyond(few, other), ends.beyond(other, few)) * (k - 1)):
                continue
            return "the counts allow two pieces"
        return None

    for few in few_ones:
        reasons = [refused(few, q) for q in left if not isinstance(q, bool)]
        if None not in reasons:
            return "; ".join(sorted({reason for reason in reasons if reason is not None}))
    return None


def table(largest: int) -> None:
    with multiprocessing.Pool() as pool:
        for number in range(3, largest + 1):
            envs = list(runs.environments(number))
            older = [why is None for why in pool.map(ends.why_not, envs, chunksize=20)]
            unit, all_ = ([why is None for why in pool.map(functools.partial(why_not, pairs=p), envs, chunksize=20)]
                          for p in ((UNIT,), PAIRS))
            assert all(x or not y for x, y in zip(unit, older)), "step REP165's condition is a special case"
            print(f"{number} runs: {len(envs):5} environments, {sum(older):5} settled by step REP165, {sum(unit):5} by "
                  f"the new count, {sum(all_):5} with weights, {len(envs) - sum(all_):2} OPEN")


def older_ones() -> None:
    for env in runs.environments(7):
        why = ends.why_not(env)
        if why is not None:
            by = "the count" if why_not(env, (UNIT,)) is None else "weights" if why_not(env, PAIRS) is None else "OPEN"
            print(f"form {env[0][0]:3}; further choices of x1 {env[0][1]}: {why}. Settled by {by}")


def poly(ways: list[str]) -> Poly:
    return Counter((way.count("0"), way.count("1")) for way in ways)


def times(p: Poly, q: Poly) -> Poly:
    result: Poly = Counter()
    for (i, j), m in p.items():
        for (k, l), n in q.items():
            result[i + k, j + l] += m * n
    return result


def balance() -> None:
    """Ten runs. `x1` waits for two more choices after the run 1010. The tree with seven ends that goes on shows the
    same four ways below 01 and below 1010."""
    read = ["00", "0100", "0101", "0110", "0111", "1000", "1001", "1010", "1011", "11"]
    tree = ["00", "01", "1000", "1001", "1010", "1011", "11"]
    four = ["00", "01", "10", "11"]

    def start(ways: list[str], marked: list[str]) -> set[str]:
        return {way + more for way in ways for more in (four if way in marked else [""])}

    assert start(read, ["1010"]) == start(tree, ["01", "1010"]), "both show the start"
    # own * (part - 1) = marks * (whole - part), without a minus sign
    own, some, whole, part = poly(["1010"]), poly(["01", "1010"]), poly(read), poly(tree)
    one, two = times(own, part) + times(some, part), own + times(some, whole)
    assert one == two
    print("Ten runs: the two sides are the same polynomial in the two weights:", dict(sorted(one.items())))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--older", action="store_true")
    parser.add_argument("--balance", action="store_true")
    options = parser.parse_args()
    if options.balance:
        balance()
    elif options.older:
        older_ones()
    else:
        table(options.runs)


if __name__ == "__main__":
    main()
