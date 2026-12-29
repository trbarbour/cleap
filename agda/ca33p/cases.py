#!/usr/bin/env python3
"""Step CA33P, the test set. It was drawn and committed before the rule for the credit was chosen, and before anything was counted or
timed (doc/reports/REPORT-CA33P.md). The questions of the first part are for choosing the rule. Those of the second part are held out.

    python3 agda/ca33p/cases.py          prints the set; it must be what agda/ca33p/cases.txt says

Each family has a range for its arguments. A draw is kept if the ordinary search visits between 300 and 60,000 nodes and gives at most
2,000 answers, by CA30Q's account in Python. Nothing about a hunt or a client is looked at.
"""
import random
import sys
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final

HERE: Final = Path(__file__).resolve().parents[1]
FROZEN: Final = HERE / "ca33p" / "cases.txt"
SEED: Final = 33_016
CHOOSING, HELD_OUT = 3, 6                                # questions of each family
NODES, ANSWERS = range(300, 60_001), 2_000


def landed(step: str) -> ModuleType:
    if step in sys.modules:
        return sys.modules[step]
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
capped: Final = landed("ca32q")                          # the client under test, with its questions and accounts
desk, base, dependent, pruning = capped.desk, capped.base, capped.dependent, capped.pruning
Ask = capped.Ask
earlier_guard: Final = base.bare_guard


def bare_guard(q: object) -> object:
    """One question more: three draws, each hidden behind a coin of its own"""
    if q.name != "h":
        return earlier_guard(q)
    Choice, Numeral, Var, Plus = pruning.Choice, pruning.Numeral, pruning.Var, pruning.Plus

    def hidden(depth: int, bound: int) -> object:
        key = (False, False, *(True,) * depth)
        return Choice((*key, True), dependent.up_to(key, Numeral(bound)), Numeral(0))
    y, w, q3 = hidden(0, q.b), hidden(3, q.c), hidden(6, q.c)
    return pruning.Guard(Plus(Var(0), Plus(Var(1), Var(2))), q.t, (y, w, q3), (y, dependent.plus(w, q3)))


base.bare_guard = bare_guard                             # so the landed accounts know it


@dataclass(frozen=True)
class Family:
    letter: str
    what: str
    draw: Callable[[random.Random], tuple[int, int, int]]


class TooMany(Exception):
    pass


class Counting(pruning.Report):
    """The account's own report, which stops when there are too many nodes"""

    def __setattr__(self, name: str, value: object) -> None:
        if name == "visits" and value > NODES[-1]:
            raise TooMany
        super().__setattr__(name, value)


def fits(a: object) -> bool:
    kept = pruning.Report
    pruning.Report = Counting
    try:
        report = pruning.go(base.seen(a.query).guard, a.fuel, None)
        return report.visits in NODES and len(report.found) <= ANSWERS
    except TooMany:
        return False
    finally:
        pruning.Report = kept


def due(r: random.Random, most: int) -> int:
    """Half of the time nothing pays, otherwise a small sum is due."""
    return 999 if r.random() < 0.5 else r.randint(0, most)


FAMILIES: Final = {
    "computed": Family("d", "a number computed from a draw", lambda r: (due(r, 40), r.randint(20, 160), 0)),
    "chain": Family("c", "two draws, many answers if something is due", lambda r: (r.randint(5, 60), r.randint(10, 60), r.randint(10, 40))),
    "dependent, short": Family("b", "the second draw goes up to the first", lambda r: (due(r, 40), r.randint(5, 25), r.randint(2, 15))),
    "dependent, long": Family("b", "the same with a long third draw", lambda r: (999, r.randint(1, 3), r.randint(40, 200))),
    "both-after": Family("p", "the guard reads one of two draws", lambda r: (due(r, 20), r.randint(40, 200), r.randint(40, 200))),
    "two hidden": Family("n", "two draws, each behind a coin", lambda r: (due(r, 30), r.randint(10, 120), r.randint(10, 120))),
    "three hidden": Family("h", "three draws, each behind a coin", lambda r: (due(r, 10), r.randint(3, 25), r.randint(3, 25)))}


@dataclass(frozen=True)
class Case:
    part: str                                            # choosing, held out
    family: str
    ask: object

    def __str__(self) -> str:
        a = self.ask
        return f"{self.part} | {self.family} | {a.text('')}"


def drawn() -> Iterator[Case]:
    for name, family in FAMILIES.items():
        r = random.Random(f"{SEED} {name}")              # so no family depends on another one
        kept: list[Case] = []
        while len(kept) < CHOOSING + HELD_OUT:
            t, b, c = family.draw(r)
            keys = desk.keys_of(family.letter, t, b, c)
            a = Ask(family.letter, t, b, c, 8, max(2, round(keys * r.uniform(0.2, 1.0))))
            if fits(a):
                kept.append(Case("choosing" if len(kept) < CHOOSING else "held out", name, a))
        yield from kept


def frozen() -> list[Case]:
    """The set as it was committed"""
    def one(line: str) -> Case:
        part, family, text = line.split(" | ")
        t, b, c, budget, fuel = map(int, text.split()[1:])
        return Case(part, family, Ask(text[0], t, b, c, budget, fuel))
    return [one(line) for line in FROZEN.read_text().splitlines()]


if __name__ == "__main__":
    sys.setrecursionlimit(100_000)
    print("\n".join(map(str, drawn())))
