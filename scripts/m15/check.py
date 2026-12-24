#!/usr/bin/env python3
"""Step M15: every recovered request again, without Lean.

    check.py DIR [--z3]

Reads the text of each system in DIR/SET.*.part and the frozen outcomes of `residual.tsv`. The result is the unknown at place 0, so the
rows of a request are the guards, `x0 - v <= 0` and `v - x0 <= 0`. A sum must add up to `A x + K <= 0` with no `A` negative and `K > 0`;
the numbers of a result must satisfy every row. `--z3` (the package z3-solver) asks Z3 as well, for whole numbers and for fractions."""
import ast
import sys
from collections import Counter
from pathlib import Path

Row = tuple[list[int], int]
HERE = Path(__file__).resolve().parent


def rows(n: int, guards: list[Row], v: int) -> list[Row]:
    unit = [1] + [0] * (n - 1)
    return [*guards, (unit, -v), ([-c for c in unit], v)]


def refutes(system: list[Row], ls: list[int]) -> bool:
    if len(ls) != len(system) or min(ls) < 0:
        return False
    total = [sum(m * cs[j] for m, (cs, _) in zip(ls, system)) for j in range(len(system[0][0]))]
    return min(total) >= 0 and sum(m * k for m, (_, k) in zip(ls, system)) > 0


def holds(system: list[Row], x: list[int]) -> bool:
    return min(x) >= 0 and all(sum(c * y for c, y in zip(cs, x)) + k <= 0 for cs, k in system)


def solver(system: list[Row], whole: bool) -> str:
    import z3
    xs = [(z3.Int if whole else z3.Real)(f"x{j}") for j in range(len(system[0][0]))]
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(*[x >= 0 for x in xs], *[z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in system])
    return str(s.check())


def multipliers(system: list[Row]) -> list[int] | None:
    """The multipliers of a sum that refutes the system, small ones, from Z3; none where there is no such sum."""
    import z3
    ls = [z3.Int(f"l{i}") for i in range(len(system))]
    s = z3.Optimize()
    s.set("timeout", 20000)
    s.add(*[l >= 0 for l in ls], z3.Sum([l * k for l, (_, k) in zip(ls, system)]) > 0,
          *[z3.Sum([l * cs[j] for l, (cs, _) in zip(ls, system)]) >= 0 for j in range(len(system[0][0]))])
    s.minimize(z3.Sum(ls))
    return [s.model().eval(l, True).as_long() for l in ls] if s.check() == z3.sat else None


def main() -> None:
    systems = {}
    for part in Path(sys.argv[1]).glob("*.part"):
        for line in part.open():
            f = line.rstrip("\n").split("\t")
            if f[0] != "#":
                systems[f[0]] = (int(f[2]), ast.literal_eval(f[-1]))
    checked: Counter = Counter()
    for line in (HERE / "residual.tsv").open():
        name, value, outcome, evidence = line.rstrip("\n").split("\t")
        n, guards = systems[name]
        system = rows(n, guards, int(value))
        if outcome == "sum":
            ls = ast.literal_eval(evidence)
            assert refutes(system, ls), f"{name} at {value}: the sum refutes nothing"
            # Where the multiplier of the equation is taken away nothing may be left: the sum is about this value only.
            assert not refutes(system, [*ls[:-2], 0, 0]), f"{name} at {value}: the guards alone suffice"
        elif outcome == "result":
            assert holds(system, ast.literal_eval(evidence)), f"{name} at {value}: no solution"
        key = (outcome,)
        if "--z3" in sys.argv:
            key = (outcome, "whole numbers: " + solver(system, True), "fractions: " + solver(system, False))
            if outcome not in ("sum", "result"):
                # With no solution in fractions there is a sum, which elimination missed at its limit.
                ls = multipliers(system) if key[2].endswith("unsat") else None
                assert ls is None or refutes(system, ls)
                print("  " + " | ".join([f"{name} at {value}", *key, *([] if ls is None else [f"a sum: {ls}"])]))
        checked[key] += 1
    for key, k in sorted(checked.items()):
        print(f"{k:6}  {' | '.join(key)}")


main()
