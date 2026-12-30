#!/usr/bin/env python3
"""Step REP165: where does a piece end that has read `x2` and not `x1`?

    python3 scripts/rep165/ends.py                      three to six runs, a second or two
    python3 scripts/rep165/ends.py --runs 7 --open      also seven runs, and the environments that are left
    python3 scripts/rep165/ends.py --certificates FILE  a line for each environment with six runs that step REP164
                                                        doesn't settle and this one does, for Kernel.lean
    python3 scripts/rep165/ends.py --all --certificates FILE  a line for each one that this step settles

`Met` (Cleap/Bridge/REP165Ends.lean): a tree with too few ends goes on for one piece where the other one ends. A piece
that ends where a run of `x2` has left `q` has to do so inside such a tree, or where the other piece does too. In the
first case the counts have no solution, in the second one the two pieces are too much alike. The condition has no
weights. This program shares no code with Lean. The environments come from `scripts/rep143/runs.py`, the trees of one
piece from `scripts/rep164/behind.py`.

`OPEN` says only that the theorems don't settle an environment.
"""

import argparse
import importlib.util
import multiprocessing
import sys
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


behind = load("rep164", "behind")
runs = behind.runs
settle = runs.settle

# A tree of choices whose leaves are values, and what the ends of a tree show, by the way to each.
Shown = Union[bool, tuple["Shown", "Shown"]]
Ends = tuple[tuple[str, Shown], ...]
Env = tuple[tuple[int, tuple[int, ...]], object, object]


def barred(b: int, d: int, whole: int, part: int) -> bool:
    """A piece with a tree of `d` ends at the start can't stop where `whole` is left and `part` ends go on."""
    return (b - 1) * (whole - part) <= (whole - 1) * (b - d)


def beyond(ends: Ends, other: Ends) -> int:
    """How far the second tree goes on where the first one ends."""
    if len(ends) == 1:
        return len(other) - 1
    if len(other) == 1:
        return 0
    return sum(beyond(behind.side(ends, bit), behind.side(other, bit)) for bit in "01")


def why_not(env: Env) -> Optional[str]:
    """What keeps the condition `Met` from holding, or `None` if it holds."""
    _, x1, x2 = env
    ways = dict(runs.ways(x1, x2))
    start = runs.cover.both(x1, x2)
    left = frozenset(ways.values())
    k, b = len(ways), len(settle.ways(start))
    if not k < b:
        return "x1 has no more ways than x2 has runs"
    # what can go on for one piece where the other one ends, at the start and elsewhere
    onward = [c for c in settle.covers(start, left) if len(c) >= k or len(c) >= 2 and behind.held(c, ways)]
    halts = [(len(settle.ways(rest)), len(c)) for rest in left for c in settle.covers(rest, left) if len(c) >= 2]

    def refused(few: Ends, q: Shown) -> Optional[str]:
        """The condition `Blocked` for one tree with too few ends."""
        n, kappa = len(few), sum(rest == q for rest in ways.values())

        def marks(ends: Ends) -> int:
            return sum(rest == q for _, rest in ends)

        c = marks(few)
        if not all(barred(b, n, *halt) for halt in halts):
            return "a piece can end elsewhere"
        if any(len(other) == n and marks(other) != c for other in onward):
            return "trees of one size differ in the ends counted"
        if not settle.lone(k, b, n) and c * b + kappa == c * n + kappa * b:
            return "the counts allow one piece"
        for other in onward:
            m = len(other)
            if not (m >= k or all(barred(b, m, *halt) for halt in halts)):
                return "the other piece can end elsewhere"
            if settle.twin(k, b, n, m) or (other == few and any(
                    not isinstance(rest, bool) and len(settle.ways(rest)) != n for _, rest in few)):
                continue
            if m != n or c * k + kappa == kappa * n + c * n:
                return "the counts allow two pieces"
            same = other == few and all(rest == q or isinstance(rest, bool) for _, rest in few)
            if not same and (n - 1) * (k - n) >= max(beyond(few, other), beyond(other, few)) * (k - 1):
                return "two trees are too much alike"
        return None

    for few in onward:
        if len(few) < k:
            reasons = [refused(few, q) for q in left if not isinstance(q, bool)]
            if None not in reasons:
                return "; ".join(sorted({reason for reason in reasons if reason is not None}))
    return None


def job(env: Env) -> tuple[bool, Optional[str]]:
    return behind.trees(env)[1] == 0, why_not(env)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=6)
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--all", action="store_true")
    options = parser.parse_args()
    lines: list[str] = []
    with multiprocessing.Pool() as pool:
        for number in range(3, options.runs + 1):
            envs = list(runs.environments(number))
            found = pool.map(job, envs, chunksize=20)
            free = sum(f for f, _ in found)
            met = sum(why is None for _, why in found)
            both = sum(f and why is None for f, why in found)
            print(f"{number} runs: {len(envs):5} environments, {free:5} settled by step REP164, {met:5} by this one, "
                  f"{len(envs) - free - met + both:3} OPEN")
            for env, (f, why) in zip(envs, found):
                form, more = env[0]
                if number == 6 and why is None and (options.all or not f):
                    lines.append(" ".join(map(str, (form, *more))) + "\n")
                elif not f and why is not None and options.open:
                    print(f"        OPEN: form {form}; further choices of x1 {more}: {why}")
    if options.certificates is not None:
        options.certificates.write_text("".join(lines))


if __name__ == "__main__":
    main()
