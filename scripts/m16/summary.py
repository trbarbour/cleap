#!/usr/bin/env python3
"""Step M16: the counts of doc/reports/REPORT-M16.md from the output of `run.sh`. Usage: summary.py DIR SET...

With the package `z3-solver` it also says, for each system that one sum refutes above the raised bounds and none at zero, and for each that
stays open, whether such a sum exists at all: multipliers that a search missed, or a solution in fractions above the bounds, which rules
all of them out (`no_sum_above`). What Z3 says is not trusted by any proof: `witness.py` prints these as terms for Lean to check."""
import ast
import sys
from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path
from statistics import median
from typing import NamedTuple

Guards = list[tuple[list[int], int]]


class System(NamedTuple):
    name: str
    n: int
    old: str        # the table with guardsClash
    why: str
    ends: str       # how raising ends
    raised: list[int]
    rounds: list[int]
    zero: dict[str, bool]   # by proposer: accepted at zero
    above: dict[str, bool]  # above the raised bounds
    above_rounds: dict[str, bool]
    limit: bool     # elimination gave up
    cert: str       # accepted above the bounds, by pairs first
    tables: tuple[str, str]
    cases: tuple[str, str]
    times: list[int]
    guards: Guards


def read(where: Path, name: str) -> list[System]:
    out = []
    for line in (where / f"{name}.root").open():
        f = line.rstrip("\n").split("\t")
        assert len(f) == 21, line
        assert f[2] == "ok", f"{f[0]}: another reading of the guards, or the bounds changed what is proposed"
        assert "LOST" not in line and "WRONG" not in line, line
        counts = {"pairs": f[8], "elim": f[11]}
        limit = f[11] == "limit"
        got = {p: [0] * 4 if c == "limit" else [int(x) for x in c.split("/")] for p, c in counts.items()}
        s = System(f[0], int(f[1]), f[3], f[4], f[5], ast.literal_eval(f[6]), ast.literal_eval(f[7]),
                   *({p: g[i] > 0 for p, g in got.items()} for i in (1, 2, 3)), limit,
                   f[10] if f[10] != "-" else f[13], (f[14], f[15]), (f[16], f[17]),
                   [int(x) for x in f[19].split("/")] if f[19] != "-" else [], ast.literal_eval(f[20]))
        if s.old == "open":
            assert (s.tables[0] == "open") != s.zero["pairs"], f"{s.name}: the table and the check at zero differ"
            assert (s.tables[1] == "open") != s.zero["elim"], f"{s.name}: the table and the check at zero differ"
        if s.old == "yes":
            assert not any(s.above.values()), f"{s.name}: a system with a solution is refuted"
        out.append(s)
    return out


def fraction(s: System, bound: list[int]) -> tuple[list[int], int] | None:
    """A solution in fractions above the bound: numerators over a common denominator."""
    import z3
    xs = z3.Reals(" ".join(f"x{i}" for i in range(s.n)))
    solver = z3.Solver()
    solver.add([x >= b for x, b in zip(xs, bound)])
    solver.add([z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in s.guards])
    if solver.check() != z3.sat:
        return None
    m = solver.model()
    v = [Fraction(str(m.eval(x, model_completion=True))) for x in xs]
    d = lcm(*(f.denominator for f in v))
    return [int(f * d) for f in v], d


def multipliers(s: System, bound: list[int]) -> list[int] | None:
    """Multipliers of a sum that is a contradiction above the bound."""
    import z3
    ls = z3.Reals(" ".join(f"l{i}" for i in range(len(s.guards)))) 
    solver = z3.Solver()
    solver.add([l >= 0 for l in ls])
    left = [z3.Sum([l * cs[i] for l, (cs, _) in zip(ls, s.guards)]) for i in range(s.n)]
    solver.add([a >= 0 for a in left])
    solver.add(z3.Sum([a * b for a, b in zip(left, bound)]) + z3.Sum([l * k for l, (_, k) in zip(ls, s.guards)]) >= 1)
    if solver.check() != z3.sat:
        return None
    m = solver.model()
    v = [Fraction(str(m.eval(l, model_completion=True))) for l in ls]
    d = lcm(*(f.denominator for f in v))
    return [int(f * d) for f in v]


def solvable(s: System) -> str:
    import z3
    xs = z3.Ints(" ".join(f"x{i}" for i in range(s.n)))
    solver = z3.Solver()
    solver.set("timeout", 5000)
    solver.add([x >= 0 for x in xs])
    solver.add([z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in s.guards])
    return str(solver.check())


def marginal(s: System) -> bool:
    return s.old == "open" and not any(s.zero.values()) and any(s.above.values())


def show(title: str, counts: Counter) -> None:
    print(f"  {title}")
    for key, k in sorted(counts.items(), key=str):
        print(f"    {k:6}  {' | '.join(map(str, key))}")


def by(d: dict[str, bool]) -> str:
    return " + ".join(p for p, b in d.items() if b) or "none"


def main() -> None:
    where, names = Path(sys.argv[1]), sys.argv[2:]
    try:
        import z3  # noqa: F401
        exact = True
    except ImportError:
        exact = False
    for name in names:
        systems = read(where, name)
        left = [s for s in systems if s.old == "open"]
        print(f"{name}: {len(systems)} systems, {len(left)} left open by guardsClash")
        show("all: the table with guardsClash | a sum at zero | above the raised bounds",
             Counter((s.old, any(s.zero.values()), any(s.above.values())) for s in systems))
        show("open: at zero | above the raised bounds | above four rounds",
             Counter((by(s.zero), by(s.above), by(s.above_rounds)) for s in left))
        show("open: how raising ends | the bounds move | refuted at zero | above the bounds",
             Counter((s.ends, any(s.raised), any(s.zero.values()), any(s.above.values())) for s in left))
        print(f"  open: elimination past its limit: {sum(s.limit for s in left)}")
        for s in filter(marginal, systems):
            why = ""
            if exact:
                z, f = multipliers(s, [0] * s.n), fraction(s, [0] * s.n)
                assert (z is None) != (f is None), s.name
                why = f"a sum at zero exists, {z}" if z else f"none at zero: {f[0]}/{f[1]}"
            print(f"  gain {s.name} {s.why} {s.ends} {s.raised} pairs {s.above['pairs']} elim "
                  f"{'limit' if s.limit else s.above['elim']} rounds {any(s.above_rounds.values())} cases {s.cases} {s.cert}; {why}")
        if exact:
            rest = [s for s in left if not any(s.zero.values()) and not any(s.above.values())]
            kinds: Counter = Counter()
            for s in rest:
                kinds[solvable(s), multipliers(s, [0] * s.n) is not None, multipliers(s, s.raised) is not None, s.cases[1]] += 1
            show("neither: natural solution by Z3 | a sum at zero exists | above the bounds exists | cases with sums", kinds)
        for what, i in [("the bounds", 0), ("four rounds", 1), ("finder by pairs", 2), ("finder by elimination", 3)]:
            for end in ["least", "climbing", "clash"]:
                ts = [s.times[i] for s in left if s.ends == end]
                if ts:
                    print(f"  {what}, {end}: median {median(ts)} µs, largest {max(ts)} µs, {len(ts)} systems")


if __name__ == "__main__":
    main()
