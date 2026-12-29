#!/usr/bin/env python3
"""Step REP164: which trees that go on are the tree of one piece behind a part of `x2`?

    python3 scripts/rep164/behind.py                      three to six runs, a second
    python3 scripts/rep164/behind.py --open               also the environments with such a tree
    python3 scripts/rep164/behind.py --left               also what steps REP143 to REP155 leave open, some minutes
    python3 scripts/rep164/behind.py --certificates FILE  a line for each settled environment, for Kernel.lean

`Free` (Cleap/Bridge/REP164Behind.lean): where one piece ends at the start, the other one doesn't know which run of `x2`
it has seen. So it goes on alike behind each of them. An environment is settled if no tree with too few ends does. The
condition has no weights. This program shares no code with Lean. The environments come from `scripts/rep143/runs.py`.

`OPEN` says only that the theorem doesn't settle an environment.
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

# A tree of choices whose leaves are values, or `None` for the form alone.
Shown = Union[bool, tuple["Shown", "Shown"]]
Form = Optional[tuple["Form", "Form"]]
Ends = tuple[tuple[str, Shown], ...]
Label = tuple[int, tuple[int, ...]]


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


places = load("rep155", "places")
parts = places.parts
runs = parts.runs
settle = runs.settle


def form_of(tree: Shown) -> Form:
    return None if isinstance(tree, bool) else (form_of(tree[0]), form_of(tree[1]))


def bare(ends: Ends) -> Optional[tuple[Form]]:
    """The form of the tree, if each end knows both fields."""
    if not all(isinstance(rest, bool) for _, rest in ends):
        return None
    if len(ends) == 1:
        return (None,)
    left, right = (bare(side(ends, bit)) for bit in "01")
    assert left is not None and right is not None
    return ((left[0], right[0]),)


def side(ends: Ends, bit: str) -> Ends:
    return tuple((way[1:], rest) for way, rest in ends if way[0] == bit)


def stripped(first: Form, whole: Form) -> set[Form]:
    """The tree that stands behind each leaf of the first one."""
    if first is None:
        return {whole}
    return set() if whole is None else stripped(first[0], whole[0]) & stripped(first[1], whole[1])


def own(rest: Shown, ends: Ends) -> set[Form]:
    """The own trees of a piece that goes on with these ends after a run of `x2` that leaves `rest`."""
    found: set[Form] = set()
    whole = bare(ends)
    if whole is not None:
        found |= stripped(form_of(rest), whole[0])
    if len(ends) == 1:
        return found | ({None} if ends[0][1] == rest else set())
    left, right = (own(rest, side(ends, bit)) for bit in "01")
    return found | {(a, b) for a in left for b in right}


def common(ends: Ends, ways: dict[str, Shown], at: str) -> set[Form]:
    """The own trees that fit behind each run of `x2` below this place."""
    if at in ways:
        return own(ways[at], ends)
    if len(ends) == 1:
        return set()
    return common(side(ends, "0"), ways, at + "0") & common(side(ends, "1"), ways, at + "1")


def held(ends: Ends, ways: dict[str, Shown]) -> bool:
    return any(common(ends, ways, at) for at in {way[:n] for way in ways for n in range(len(way) + 1)})


Env = tuple[Label, object, object]


def trees(env: Env) -> tuple[int, int]:
    """How many trees with too few ends show the start, and how many of them are the tree of one piece."""
    _, x1, x2 = env
    ways = dict(runs.ways(x1, x2))
    start = runs.cover.both(x1, x2)
    assert len(ways) <= len(settle.ways(start))
    few = [c for c in settle.covers(start, frozenset(ways.values())) if 2 <= len(c) < len(ways)]
    return len(few), sum(held(c, ways) for c in few)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--left", action="store_true")
    parser.add_argument("--certificates", type=Path)
    options = parser.parse_args()
    with multiprocessing.Pool() as pool:
        for number in range(3, 7):
            envs = list(runs.environments(number))
            found = pool.map(trees, envs, chunksize=20)
            free = {env[0] for env, (_, n) in zip(envs, found) if n == 0}
            print(f"{number} runs: {len(envs):5} environments, {len(free):5} settled, {len(envs) - len(free):4} OPEN. "
                  f"Without a tree with too few ends: {sum(few == 0 for few, _ in found)}")
        print(f"        six runs, how many trees are left: {dict(sorted(Counter(n for _, n in found if n).items()))}")
        if options.open:
            for env, (_, n) in zip(envs, found):
                if n:
                    print(f"        OPEN: form {env[0][0]}; further choices of x1 {env[0][1]}: {n} trees")
        if options.certificates is not None:
            options.certificates.write_text("".join(
                " ".join(map(str, (form, *more))) + "\n" for (form, more), _, _ in envs if (form, more) in free))
        if options.left:
            older = {label for label, kind, _ in pool.map(runs.job, envs, chunksize=20) if kind == "open"}
            assert len(older) == 243, "REPORT-REP143"
            job = functools.partial(parts.job, excluded=places.excluded)
            left = {label: kinds for label, kinds, _ in
                    pool.map(job, [env for env in envs if env[0] in older], chunksize=4) if kinds}
            assert len(left) == 93, "REPORT-REP155"
            print(f"{len(left):6}  environments with six runs that step REP155 leaves open. What is left, and how "
                  "many of them are settled now:")
            for kinds, n in Counter(left.values()).most_common():
                print(f"{n:12} {sum(label in free for label, k in left.items() if k == kinds):4}  " + "; ".join(kinds))
            for label, kinds in left.items():
                if label not in free:
                    print(f"        OPEN: form {label[0]}; further choices of x1 {label[1]}: " + "; ".join(kinds))


if __name__ == "__main__":
    main()
