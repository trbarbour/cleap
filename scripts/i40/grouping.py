#!/usr/bin/env python3
"""Step I40: how much time another grouping of the self-tests would save on later landings.

    scripts/i40/grouping.py            the tables of doc/reports/REPORT-I40.md (about 1 minute)

It reads two files that `scripts/i37/snapshot.py` wrote, and nothing else: I37's own (landings up to its base) and `later.json.gz`
(the finished landings after it). A grouping is chosen on earlier landings and judged on later ones. Tests: `test_i40.py`.

The unit is one file of `scripts/checks.d/`: each runs in a process of its own and they share no state (the runner's rule), so
any grouping runs the same checks on the same inputs; `Grouping` refuses a file that is left out or stands twice.

The model. `scripts/i37/landing_path.py` gives a landing's run as a graph of jobs. Here a self-test job is a machine: its wait for
a runner, its own overhead (checkout, toolchain, the store) and its speed. The speed is the time of the tests it ran, over what
the same tests usually take (medians of the training landings). A test that moves to another machine takes its recorded time,
rescaled from the old machine's speed to the new one's. Which machine a group would get is chance, so each figure is the mean over
all 24 ways to give four groups to the four recorded machines, for today's grouping (the control) as for the others. With today's
grouping and the machines as they were, the model gives back the recorded end of the run, which `Case.of` asserts.
"""
from __future__ import annotations

import itertools
import statistics
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from functools import cached_property
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "i37")]
import landing_path as lp  # noqa: E402

LATER: Final = HERE / "later.json.gz"
LABELS: Final = "abcd"
REST: Final = "the rest"            # what a job does after its last test, within a second


@dataclass(frozen=True)
class Grouping:
    """Which files run in which job. Every file stands in exactly one of the four."""
    name: str
    group: Mapping[str, str]        # file to label

    def __post_init__(self) -> None:
        assert set(self.group.values()) == set(LABELS), "a group without a file, or an unknown one"

    @staticmethod
    def of(name: str, parts: Sequence[Iterable[str]], files: frozenset[str]) -> Grouping:
        listed = [(f, g) for g, part in zip(LABELS, parts, strict=True) for f in part]
        assert len(listed) == len(files) and {f for f, _ in listed} == files, "a file is left out, unknown or stands twice"
        return Grouping(name, dict(listed))

    def parts(self) -> list[list[str]]:
        return [sorted(f for f, g in self.group.items() if g == label) for label in LABELS]

    def changed(self, other: Grouping) -> list[str]:
        return sorted(f for f in self.group if self.group[f] != other.group[f])

    def named_like(self, other: Grouping) -> Grouping:
        """The same groups under the labels that leave the most files where `other` has them."""
        def renamed(p: Sequence[str]) -> Grouping:
            return Grouping(self.name, {f: p[LABELS.index(g)] for f, g in self.group.items()})
        return min((renamed(p) for p in itertools.permutations(LABELS)), key=lambda g: len(g.changed(other)))


# What the files stated on their first line at the base, d99d033. Written down here, so that a later move changes no figure.
STATED: Final[Mapping[str, tuple[str, ...]]] = {
    "a": ("061-E10-bridge-instance", "090-E8-rollback", "100-E9-test-options", "110-G6-import-order",
          "140-CB1-pruner", "150-I14-import-bounds", "150-I15-modules", "151-I15-hidden-bodies", "152-I18-closers",
          "154-I21-sparse-cases", "155-I21-second-kernel"),
    "b": ("005-I10-runner", "010-text-rules", "015-compat", "020-audit-fixtures", "040-E4-import-check",
          "050-E4-coverage-jobs", "062-E11-number-lift", "064-E14-derived-twice", "141-CB1-store",
          "153-I21-value-readers"),
    "c": ("060-E5-registration", "063-E13-providers", "065-I10-memo-split", "080-E7-gate-bypass",
          "130-check-self-tests"),
    "d": ("070-E6-expected-checked", "120-P17-keys-pins"),
}


def today() -> Grouping:
    return Grouping.of("today's", [STATED[label] for label in LABELS], frozenset(f for part in STATED.values() for f in part))


@dataclass(frozen=True)
class Machine:
    before: float                   # from the end of the build to the first test: the wait and the overhead
    after: float                    # from the last test to the job's end
    speed: float                    # its tests' time over what they usually take: 1.1 is a slow machine


@dataclass(frozen=True)
class Case:
    """A landing's run, as far as the grouping can change it."""
    pr: int
    route: str
    recorded: float                 # the whole run as it was, seconds
    build: float                    # when the build ended
    beside: float                   # when the last job ended that doesn't need the build (the Agda study, the source checks)
    behind: float                   # from the end of the build to the end of the audit and of the import checks
    green: float                    # the wait and the run of the final verdict
    machines: tuple[Machine, ...]
    seconds: Mapping[str, float]    # each test's time on a machine of speed 1
    stood: Mapping[str, int]        # the machine that ran it

    @staticmethod
    def of(x: lp.Landing, usual: Mapping[str, float], same_speed: bool = False) -> Case:
        """`same_speed`: the other extreme, in which a recorded time belongs to the test alone and no machine is slower."""
        ends = x.run.ends()
        jobs = [j for n, j in sorted(x.run.jobs.items()) if lp.kind(n) == "self-test"]
        machines: list[Machine] = []
        seconds: dict[str, float] = {}
        stood: dict[str, int] = {}
        for i, j in enumerate(jobs):
            tests = [s for s in j.segments if s.stage == lp.SELF_TEST and s.what != REST]
            took = sum(s.seconds for s in tests)
            speed = 1.0 if same_speed else took / sum(usual[s.what] for s in tests)
            after = sum(s.seconds for s in j.segments[j.segments.index(tests[-1]) + 1:])
            machines.append(Machine(j.wait + j.runs - took - after, after, speed))
            seconds |= {s.what: s.seconds / speed for s in tests}
            stood |= {s.what: i for s in tests}
        rest = [n for n in x.run.jobs if n not in ("all green", "build") and lp.kind(n) != "self-test"]
        beside = max(ends[n] for n in rest if "build" not in x.run.jobs[n].needs)
        behind = max(ends[n] for n in rest if "build" in x.run.jobs[n].needs) - ends["build"]
        green = x.run.jobs["all green"]
        case = Case(x.pr, x.route, x.run.length(), ends["build"], beside, behind, green.wait + green.runs, tuple(machines), seconds, stood)
        assert abs(case.length_with([[f for f, i in stood.items() if i == m] for m in range(len(jobs))], range(len(jobs))) - case.recorded) < 1e-6
        return case

    def length_with(self, parts: Sequence[Iterable[str]], order: Iterable[int]) -> float:
        """The run's length if part k runs on machine order[k]."""
        ends = (self.build + m.before + m.speed * sum(self.seconds.get(f, 0.0) for f in part) + m.after
                for part, m in zip(parts, (self.machines[i] for i in order), strict=True))
        return max(self.others, *ends) + self.green

    @property
    def others(self) -> float:
        return max(self.beside, self.build + self.behind)

    def lengths(self, g: Grouping) -> list[float]:
        """One for each way to give the groups to the machines, in one order for every grouping."""
        assert len(self.machines) == len(LABELS)
        loads = [sum(self.seconds.get(f, 0.0) for f in part) for part in g.parts()]
        at = [[self.build + m.before + m.speed * load + m.after for m in self.machines] for load in loads]
        return [max(self.others, *(row[i] for row, i in zip(at, order))) + self.green for order in itertools.permutations(range(len(LABELS)))]

    def expected(self, g: Grouping) -> float:
        return statistics.fmean(self.lengths(g))

    def minutes(self, g: Grouping) -> float:
        """Machine minutes of the tests, at the mean speed of the four machines."""
        assert self.seconds.keys() <= g.group.keys()
        return statistics.fmean(m.speed for m in self.machines) * sum(self.seconds.values()) / 60


# ---------------------------------------------------------------------------------------------------------------
# Choosing a grouping. Each way reads the training landings only, and gives the same answer each time.

def usual_times(xs: Sequence[lp.Landing], files: Iterable[str]) -> dict[str, float]:
    """The median of each test's recorded time; a file that no landing recorded (0 s, or new) counts 0.5 s."""
    seen = [{s.what: s.seconds for j in x.run.jobs.values() for s in j.segments if s.stage == lp.SELF_TEST} for x in xs]
    return {f: max(statistics.median(times), 0.5) if (times := [t[f] for t in seen if f in t]) else 0.5 for f in files}


def longest_first(usual: Mapping[str, float]) -> Grouping:
    """The longest file next, to the group with the least so far."""
    parts: list[list[str]] = [[] for _ in LABELS]
    for f in sorted(usual, key=lambda f: (-usual[f], f)):
        min(parts, key=lambda p: sum(usual[g] for g in p)).append(f)
    return Grouping.of("longest first", parts, frozenset(usual))


def neighbours(g: Grouping, swaps: bool = True) -> Iterable[Grouping]:
    """One file moved, or two exchanged."""
    files = sorted(g.group)
    for f in files:
        for label in LABELS:
            if label != g.group[f]:
                there = {**g.group, f: label}
                if set(there.values()) == set(LABELS):
                    yield Grouping(g.name, there)
    if swaps:
        for f, h in itertools.combinations(files, 2):
            if g.group[f] != g.group[h]:
                yield Grouping(g.name, {**g.group, f: g.group[h], h: g.group[f]})


def cost(cases: Sequence[Case]) -> Callable[[Grouping], float]:
    return lambda g: statistics.fmean(c.expected(g) for c in cases)


def descend(start: Grouping, name: str, f: Callable[[Grouping], float]) -> Grouping:
    """Moves and exchanges while one of them helps by more than 0.01 s, the best one each time."""
    g, at = replace(start, name=name), f(start)
    while True:
        best = min(neighbours(g), key=f)
        if f(best) >= at - 0.01:
            return g
        g, at = best, f(best)


def few_moves(start: Grouping, n: int, f: Callable[[Grouping], float]) -> Grouping:
    """The best n single moves, one after another."""
    g = replace(start, name=f"{n} moved")
    for _ in range(n):
        g = min(neighbours(g, swaps=False), key=f)
    return g


def candidates(control: Grouping, usual: Mapping[str, float], train: Sequence[Case]) -> list[Grouping]:
    f = cost(train)
    lpt = longest_first(usual)
    found = [few_moves(control, 1, f), few_moves(control, 2, f), few_moves(control, 3, f), lpt, descend(lpt, "least training time", f)]
    return [g.named_like(control) for g in found]


# ---------------------------------------------------------------------------------------------------------------
# Judging one.

@dataclass(frozen=True)
class Judged:
    grouping: Grouping
    saved: tuple[float, ...]        # for each landing, the control's mean length less the grouping's
    worse: float                    # the share of landings and machine orders in which the grouping is slower by over 1 s
    worst: float                    # the largest such loss, the machines being the same for both

    @property
    def median(self) -> float:
        return statistics.median(self.saved)

    @property
    def mean(self) -> float:
        return statistics.fmean(self.saved)


def judge(g: Grouping, control: Grouping, cases: Sequence[Case], changed: Sequence[Case] | None = None) -> Judged:
    """The control on `cases`; the grouping on the same landings, or on `changed`, which are they with other times."""
    after = cases if changed is None else changed
    assert [c.pr for c in cases] == [c.pr for c in after]
    pairs = [(a, b) for c, d in zip(cases, after) for a, b in zip(c.lengths(control), d.lengths(g))]
    return Judged(g, tuple(c.expected(control) - d.expected(g) for c, d in zip(cases, after)),
                  statistics.fmean(b > a + 1 for a, b in pairs), max(0.0, max(b - a for a, b in pairs)))


# What if.

def longer(c: Case, f: str, seconds: float) -> Case:
    return replace(c, seconds={**c.seconds, f: c.seconds.get(f, 0.0) + seconds})


def shorter(c: Case, f: str, share: float) -> Case:
    """The test takes this share of its time."""
    return replace(c, seconds={**c.seconds, f: c.seconds.get(f, 0.0) * share})


def earlier(c: Case, by: float) -> Case:
    """The build ends sooner, and with it all that waits for it. The Agda study and the source checks stay where they were."""
    return replace(c, build=c.build - by)


@dataclass(frozen=True)
class Data:
    control: Grouping
    before: tuple[lp.Landing, ...]      # three groups
    train: tuple[lp.Landing, ...]       # I37's landings with four groups
    later: tuple[lp.Landing, ...]       # after I37's base

    @cached_property
    def usual(self) -> dict[str, float]:
        return usual_times(self.train, self.control.group)


def tested(xs: Iterable[lp.Landing], groups: int) -> tuple[lp.Landing, ...]:
    return tuple(x for x in xs if sum(lp.kind(n) == "self-test" for n in x.run.jobs) == groups)


def data() -> Data:
    first, second = lp.read(lp.DATA)[0], lp.read(LATER)[0]
    assert not {x.pr for x in first} & {x.pr for x in second}
    return Data(today(), tested(first, 3), tested(first, 4), tested(second, 4))


if __name__ == "__main__":
    import tables  # noqa: E402
    tables.main()
