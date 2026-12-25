#!/usr/bin/env python3
"""Step M21: every result again, without Lean and without this step's text of the systems.

    check.py DIR DIR15 [--z3]

The systems are read from DIR15, which `scripts/m15/run.sh` wrote with the landed generator, and must be those of DIR. Checked for each of the
eleven results that step M15 recorded and for each found here: one natural number for each unknown, every guard, and the result, which is the
number at place 0. The requests have no public value, so there is no environment to read. A number more or less at place 0 must be refused.
`--z3` (the package z3-solver) asks Z3 as well: whether a request without a result has a solution at all, in numbers and in fractions, and whether
a smaller box than the one reported has a solution."""
import ast
import sys
from collections import Counter
from pathlib import Path

from summary import Line, Row, read, stored


def why(n: int, guards: list[Row], v: int, x: list[int]) -> str | None:
    if len(x) != n:
        return "length"
    if not all(type(y) is int and y >= 0 for y in x):
        return "not natural"
    for i, (cs, k) in enumerate(guards):
        if len(cs) != n or sum(c * y for c, y in zip(cs, x, strict=True)) + k > 0:
            return f"guard {i + 1}"
    return None if x[0] == v else "result"


def solver(x: Line, whole: bool, bound: int | None = None) -> str:
    import z3
    xs = [(z3.Int if whole else z3.Real)(f"x{j}") for j in range(x.unknowns)]
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(xs[0] == x.value, *[y >= 0 for y in xs], *[y <= bound for y in xs if bound is not None],
          *[z3.Sum([c * y for c, y in zip(cs, xs)]) + k <= 0 for cs, k in x.guards])
    return str(s.check())


def main() -> None:
    systems: dict[str, tuple[int, list[Row]]] = {}
    for part in Path(sys.argv[2]).glob("*.part"):
        for text in part.open():
            f = text.rstrip("\n").split("\t")
            if f[0] != "#":
                systems[f[0]] = (int(f[2]), ast.literal_eval(f[-1]))
    seek, control = read(Path(sys.argv[1]) / "seek"), read(Path(sys.argv[1]) / "control")
    for x in seek + control:
        assert systems[x.system] == (x.unknowns, x.guards), f"{x.system}: another system"
    for (name, v), numbers in stored().items():
        assert why(*systems[name], v, numbers) is None, f"{name} at {v}: a recorded result fails"
    print(f"{len(stored())} recorded results hold")
    refused: Counter = Counter()
    for x in seek:
        if x.numbers is not None:
            assert why(x.unknowns, x.guards, x.value, x.numbers) is None, x
            assert max(x.numbers) <= int(x.side), x
            for d in (-1, 1):
                r = why(x.unknowns, x.guards, x.value, [x.numbers[0] + d, *x.numbers[1:]])
                assert r is not None
                refused[r.split()[0]] += 1
    print(f"{sum(x.numbers is not None for x in seek)} results hold; one more or one less at place 0 is refused: {dict(refused)}")
    if "--z3" in sys.argv:
        for x in seek:
            if x.numbers is None:
                print(f"  {x.system} at {x.value}: whole numbers {solver(x, True)}, fractions {solver(x, False)}")
            elif x.side != "0":
                assert solver(x, True, (int(x.side) - 1) // 2) == "unsat", x
        print("no smaller box of the list has a solution")
        print("the control, whole numbers:", dict(Counter(solver(x, True) for x in control)))


main()
