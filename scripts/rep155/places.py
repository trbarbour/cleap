#!/usr/bin/env python3
"""Step REP155: which environments are settled if two trees are also compared place by place?

    python3 scripts/rep155/places.py                    the 158 that step REP154 leaves open, eight minutes, four cores
    python3 scripts/rep155/places.py --open              also the environments that are left
    python3 scripts/rep155/places.py --certificates FILE  a line for each settled environment, for Kernel.lean

`Placed₂` (Cleap/Bridge/REP155Places.lean) is the condition of step REP154 with one more reason why two trees can't go
on for the two pieces: they have equally many ends, and differ in places. This program shares no code with Lean. The
rest of the condition, the fractions and what is open come from `scripts/rep154/parts.py`.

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


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


parts = load("rep154", "parts")
Ends = tuple[tuple[str, object], ...]


def beyond(c: Ends, c2: Ends) -> int:
    """How many ends more the second tree has below the ends of the first one."""
    return sum(max(0, sum(way.startswith(end) for way, _ in c2) - 1) for end, _ in c)


def uneven(k: int, b: int, d: int, more: int) -> bool:
    return (2 * b - d - k) * (k - d) != (k - 1) * (b - k) and (d - 1) * (k - d) < more * (k - 1)


def excluded(c: Ends, c2: Ends, runs: int, ways: int) -> bool:
    if parts.same_tree(c, c2, runs, ways):
        return True
    return len(c) == len(c2) and uneven(runs, ways, len(c), max(beyond(c, c2), beyond(c2, c)))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--certificates", type=Path)
    options = parser.parse_args()
    six = {label for label, kind, _ in parts.runs.table(6) if kind == "open"}
    five = {label for label, kind, _ in parts.runs.table(5) if kind == "open"}
    assert (len(six), len(five)) == (243, 2), "REPORT-REP143"
    with multiprocessing.Pool() as pool:
        old = pool.map(parts.job, [env for env in parts.runs.environments(6) if env[0] in six], chunksize=4)
        left = {label for label, kinds, _ in old if kinds}
        assert len(left) == 158, "REPORT-REP154"
        job = functools.partial(parts.job, excluded=excluded)
        found = pool.map(job, [env for env in parts.runs.environments(6) if env[0] in left], chunksize=4)
        last = pool.map(job, [env for env in parts.runs.environments(5) if env[0] in five])
    settled = [(label, pairs) for label, kinds, pairs in found if not kinds]
    print(f"{len(found):6}  environments that step REP154 leaves open")
    print(f"{len(settled):6}  settled if the trees are compared place by place. Pairs of fractions for the rest: "
          f"{dict(sorted(Counter(len(pairs) for _, pairs in settled).items()))}")
    print(f"{len(found) - len(settled):6}  OPEN. What is left:")
    for kinds, n in Counter(kinds for _, kinds, _ in found if kinds).most_common():
        print(f"{n:12}  " + "; ".join(kinds))
    print(f"        the two with five runs that step REP132 leaves open: {[kinds for _, kinds, _ in last]}")
    if options.open:
        for label, kinds, _ in found:
            if kinds:
                print(f"        OPEN: form {label[0]}; further choices of x1 {label[1]}: " + "; ".join(kinds))
    if options.certificates is not None:
        options.certificates.write_text("".join(parts.line(label, pairs) + "\n" for label, pairs in settled))


if __name__ == "__main__":
    main()
