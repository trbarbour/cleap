#!/usr/bin/env python3
"""Step M26: every point again, without Lean.

    check.py DIR [--z3]

The 10,000 systems of set E are generated here from the seed, by another program than Lean's, and must be those of DIR. Each point of
`answers.tsv` is checked: a natural number for each unknown, every guard, and the output, which is the number at place 0. Then the controls, for every
point: a number that is changed until a guard fails, the next system with a point, and another output. `--z3` (the package z3-solver) asks Z3
about the requests without a point. That is an observation from outside, and nothing in the manifest depends on it."""
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path

from manifest import Entry, Row, frozen, index, requested, seek

System = tuple[int, list[Row]]


def draws(seed: int) -> Iterator[int]:
    """The numbers of Lean's `StdGen` from `mkStdGen seed`."""
    a, b = seed % 2147483562 + 1, seed // 2147483562 % 2147483398 + 1
    while True:
        a, b = 40014 * a % 2147483563, 40692 * b % 2147483399
        yield a - b if a > b else a - b + 2147483562


def systems() -> list[System]:
    raw = draws(17)

    def rnd(lo: int, hi: int) -> int:
        return lo + (next(raw) - 1) % (hi - lo + 1)

    out: list[System] = []
    for _ in range(10000):
        n, m = rnd(3, 5), rnd(4, 7)
        guards: list[Row] = []
        for _ in range(m):
            cs = [rnd(-2, 2) for _ in range(n)]
            guards.append((cs[::-1], rnd(-3, 3)))
        out.append((n, guards[::-1]))
    return out


def why(system: System, x: list[int], output: int) -> str | None:
    n, guards = system
    if len(x) != n:
        return "length"
    for i, (cs, k) in enumerate(guards):
        assert len(cs) == n
        if sum(c * y for c, y in zip(cs, x, strict=True)) + k > 0:
            return f"guard {i + 1}"
    return None if x[0] == output else "output"


def mutated(system: System, x: list[int]) -> list[int]:
    """The point with one number raised by the least amount after which a guard fails."""
    for d in range(1, 10000):
        for j in range(len(x)):
            y = [*x[:j], x[j] + d, *x[j + 1:]]
            if why(system, y, y[0]) is not None:
                return y
    raise AssertionError("no guard ever fails")


def outside(system: System, whole: bool) -> str:
    import z3  # type: ignore[import-untyped]
    xs = [(z3.Int if whole else z3.Real)(f"x{j}") for j in range(system[0])]
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(*[y >= 0 for y in xs], *[z3.Sum([c * y for c, y in zip(cs, xs)]) + k <= 0 for cs, k in system[1]])
    return str(s.check())


def main() -> None:
    drawn, entries = systems(), frozen()
    assert {e.system: e.before for e in entries} == requested(), "not the requests of step M17"
    for line in seek(Path(sys.argv[1])):
        assert drawn[index(line.entry)] == (line.unknowns, line.guards), f"{line.entry.system}: another system"
    print(f"{len(entries)} requests with different keys, the same systems from both programs")
    points: list[tuple[Entry, list[int], int]] = []
    for e in entries:
        if e.numbers is not None and e.output is not None:
            assert why(drawn[index(e)], e.numbers, e.output) is None, e
            assert max(e.numbers) <= int(e.side), e
            points.append((e, e.numbers, e.output))
    print(f"{len(points)} points hold")
    controls: dict[str, Counter[str]] = {"mutated point": Counter(), "wrong system": Counter(), "wrong output": Counter()}
    for (e, x, v), (other, _, _) in zip(points, points[1:] + points[:1]):
        y = mutated(drawn[index(e)], x)
        controls["mutated point"][(why(drawn[index(e)], y, y[0]) or "accepted").split()[0]] += 1
        controls["wrong system"][(why(drawn[index(other)], x, v) or "accepted").split()[0]] += 1
        controls["wrong output"][why(drawn[index(e)], x, v + 1) or "accepted"] += 1
    for title, replies in controls.items():
        print(f"  {title}: {dict(replies)}")
    if "--z3" in sys.argv:
        left = [e for e in entries if e.numbers is None]
        print("without a point, by Z3 (whole numbers, fractions):", sorted(Counter(
            (e.reply, e.before, outside(drawn[index(e)], True), outside(drawn[index(e)], False)) for e in left).items()))
        for e in left:
            if outside(drawn[index(e)], True) != "unsat":
                print("  look at", e.system)


if __name__ == "__main__":
    main()
