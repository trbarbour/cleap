#!/usr/bin/env python3
"""Step M124: checks the runs of `m124` without Lean, and compares the plans.

    summary.py DIR SET...

Each derivation is worked out by `scripts/m26/join.py` from the original rows, and each point is put into them."""
import sys
from ast import literal_eval
from collections import Counter
from collections.abc import Callable
from math import gcd
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m26")]
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

WAYS = ("scan", "divided", "shared", "quarter", "half", "extra", "scan2", "divided2")
PLANS = ("shared", "quarter", "half", "extra")
BUDGETS = ((1000, 10), (1000, 100), (1000, 1000), (12, 1000))
Row = tuple[list[int], int]


class Request(NamedTuple):
    name: str
    unknowns: int
    rows: list[Row]

    @property
    def divisible(self) -> bool:
        return any(gcd(*cs) > 1 for cs, _ in self.rows)


class Run(NamedTuple):
    reply: str
    first: tuple[int, int]
    second: tuple[int, int] | None
    micros: int
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply != "stopped"

    @property
    def steps(self) -> int:
        return self.first[0] + (self.second[0] if self.second else 0)

    @property
    def divisors(self) -> int:
        return self.first[1] + (self.second[1] if self.second else 0)


Case = dict[str, Run]
checked: set[tuple[str, str]] = set()


def requests(path: Path) -> list[Request]:
    out = []
    for text in path.open():
        name, n, guards = text.rstrip("\n").split("\t")
        out.append(Request(name, int(n), [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]))
    return out


def check(r: Request, reply: str, evidence: str) -> None:
    if reply == "stopped" or (r.name, evidence) in checked:
        return
    if reply == "excluded":
        assert derived((r.unknowns, r.rows), evidence), f"{r.name}: the derivation fails"
    else:
        y = literal_eval(evidence)
        assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), r.name
    checked.add((r.name, evidence))


def read(path: Path, asked: list[Request], budget: tuple[int, int]) -> list[Case]:
    """The runs of each request, checked: evidence, budgets, and what `M124Retry` proves."""
    lines = path.read_text().splitlines()
    assert len(lines) == len(asked) * len(WAYS), path
    out = []
    for i, r in enumerate(asked):
        case: Case = {}
        for way, text in zip(WAYS, lines[i * len(WAYS):(i + 1) * len(WAYS)], strict=True):
            name, word, reply, a, b, c, d, micros, evidence = text.split("\t")
            assert (name, word) == (r.name, way), text
            check(r, reply, evidence)
            case[way] = Run(reply, (int(a), int(b)), None if c == "-" else (int(c), int(d)), int(micros), evidence)
        for way, run in case.items():
            times = 2 if way in ("extra", "scan2", "divided2") else 1
            assert run.steps <= times * budget[0] and run.divisors <= times * budget[1], (r.name, way)
        assert not {"excluded", "point"} <= {x.reply for x in case.values()}, f"{r.name}: a contradiction"
        if r.divisible:
            for way in ("shared", "extra"):
                assert not case["divided"].answered or case[way].evidence == case["divided"].evidence, (r.name, way)
            assert not case["scan"].answered or case["extra"].answered, r.name
        else:
            for way in PLANS:
                assert case[way]._replace(micros=0) == case["scan"]._replace(micros=0), (r.name, way)
        out.append(case)
    return out


def kinds(cases: list[Case], keep: Callable[[Case], bool], way: str) -> str:
    c = Counter(x[way].reply for x in cases if keep(x))
    return f"{c['excluded']}e {c['point']}p"


def against(cases: list[Case], way: str, base: str) -> str:
    """Answers of `way` that `base` doesn't have, and the other way round: exclusions and points."""
    return (f"+{kinds(cases, lambda x: x[way].answered and not x[base].answered, way)} "
            f"-{kinds(cases, lambda x: x[base].answered and not x[way].answered, base)}")


def table(cases: list[Case]) -> None:
    lost = [x for x in cases if x["scan"].answered and not x["divided"].answered]
    print(f"    lost by dividing: {kinds(lost, lambda _: True, 'scan')}")
    for way in WAYS:
        runs = [x[way] for x in cases]
        again = [x for x in runs if x.second]
        recovered = sum(x[way].answered for x in lost)
        line = (f"    {way:8} answers {sum(x.answered for x in runs)}; recovered {recovered}; against divided {against(cases, way, 'divided')}; against scan {against(cases, way, 'scan')}; "
                f"steps {sum(x.steps for x in runs)}, divisors {sum(x.divisors for x in runs)}; µs {sum(x.micros for x in runs)}")
        if way in PLANS:
            line += (f"; second searches {len(again)} with {sum(x.answered for x in again)} answers, their steps {sum(x.second[0] for x in again if x.second)}, "
                     f"divisors {sum(x.second[1] for x in again if x.second)}")
        if way == "extra":
            line += f"; against divided2 {against(cases, way, 'divided2')}, against scan2 {against(cases, way, 'scan2')}"
        print(line)


def main() -> None:
    where = Path(sys.argv[1])
    everything: dict[tuple[int, int], list[Case]] = {b: [] for b in BUDGETS}
    for name in sys.argv[2:]:
        asked = requests(where / f"{name}.in")
        print(f"\n== {name}: {len(asked)} requests, {sum(r.divisible for r in asked)} with a guard that has a common divisor")
        for budget in BUDGETS:
            cases = read(where / f"{name}.{budget[0]}.{budget[1]}", asked, budget)
            everything[budget] += cases
            print(f"  {budget[0]} steps, {budget[1]} divisors")
            table(cases)
    print("\n== all sets")
    for budget, cases in everything.items():
        print(f"  {budget[0]} steps, {budget[1]} divisors")
        table(cases)


if __name__ == "__main__":
    main()
