#!/usr/bin/env python3
"""Step M71: how often two orders give different solutions back.

    measure.py DIR

DIR has the runs of step M53's program (`scripts/m53/run.sh DIR`), which that step's script has checked already: each order of the hidden unknowns of each system,
with the solution that is put back for each point of the kept unknowns with numbers below 4. Orders are compared that took the same unknowns out, in another order.
What is counted was fixed before the first run.

  the same      all these orders give the same solution back
  a least one   and no solution with hidden numbers below BOX has a smaller number at any place

By `lift_least` the solutions are the same wherever a least one exists, so a difference is also a proof that there is none. Two claims are tried on each point: that a
reader of the kept numbers says the same for all orders, and that the solution is the first one in the order in which its numbers are put back (`lift_first`)."""
import importlib.util
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m44", HERE.parent / "m44/measure.py")
assert spec is not None and spec.loader is not None
m44: Any = importlib.util.module_from_spec(spec)
sys.modules["m44"] = m44
spec.loader.exec_module(m44)

Point = tuple[int, ...]
SIDE, BOX = 4, 7


def numbers(s: str) -> Point:
    return tuple(map(int, s.split(","))) if s else ()


def main() -> None:
    out = Path(sys.argv[1])
    for name, rs in m44.requests().items():
        # the solutions for each system, each set of unknowns that are out and each point, by order
        found: dict[str, dict[frozenset[int], dict[Point, list[str]]]] = defaultdict(lambda: defaultdict(dict))
        for line in (out / f"{name}.out").read_text().splitlines():
            system, _, _, taken, _, _, _, points = line.split("\t")
            if len(numbers(taken)) > 1:
                found[system][frozenset(numbers(taken))][numbers(taken)] = points.split(";")
        systems = differ = groups = points_ = same = least = firsts = 0
        for r in rs:
            sets = {k: v for k, v in found[r.name].items() if len(v) > 1}
            if not sets:
                continue
            systems += 1
            other = False
            for gone, by in sets.items():
                groups += 1
                kept = [x for x in range(r.unknowns) if x not in gone]
                for j, y in enumerate(product(range(SIDE), repeat=len(kept))):
                    texts = {o: v[j] for o, v in by.items()}
                    assert len({t == "-" for t in texts.values()}) == 1
                    if "-" in texts.values():
                        continue
                    points_ += 1
                    zs = {o: numbers(t) for o, t in texts.items()}
                    assert all(tuple(z[x] for x in kept) == y for z in zs.values())
                    solutions = []
                    for t in product(range(BOX), repeat=len(gone)):
                        at = dict(zip(kept, y, strict=True)) | dict(zip(sorted(gone), t, strict=True))
                        z = tuple(at[x] for x in range(r.unknowns))
                        if all(m44.total(g, z) <= 0 for g in r.guards):
                            solutions.append(z)
                    for o, z in zs.items():
                        back = o[::-1]
                        assert all(tuple(z[x] for x in back) <= tuple(s[x] for x in back) for s in solutions), (r.name, o, z)
                        firsts += 1
                    if len(set(zs.values())) == 1:
                        same += 1
                        z = next(iter(zs.values()))
                        least += all(a <= b for s in solutions for a, b in zip(z, s, strict=True))
                    else:
                        other = True
            differ += other
        print(f"{name}: {systems} systems with two orders that take the same unknowns out, {groups} such sets, {points_} points with a solution; the same solution {same}, "
              f"of these a least one {least}; another one {points_ - same}, in {differ} systems; {firsts} solutions are the first ones")


if __name__ == "__main__":
    main()
