#!/usr/bin/env python3
"""Two ways to deal the Agda studies to jobs, compared offline (step CAF15; doc/reports/REPORT-CAF15.md).

    sched.py rules      both ways on small cases with known answers, and records that are missing, cancelled or slow
    sched.py estimate   what a group's time is estimated from, and how good that is
    sched.py compare    the study at BASE under both ways, with three jobs and with five

*In turn* is the way of agda/scripts/check.sh: the directories in the order of their names, one to each job after another.
*Balanced* takes the longest first, by estimate, and gives each to the job that is then ready soonest, with a penalty for
large groups in one job. A job starts its groups in the script's order, or the longest first by estimate. Files, groups and imports come from CAF6's functions, and all figures from records that have landed.
Nothing here runs Agda, asks GitHub or writes a file. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import math
import random
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from functools import cache, partial
from pathlib import Path
from typing import Final, NewType

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caf6"))
import assign  # noqa: E402
import replay  # noqa: E402

BASE: Final = "6e98e1c3dd945540de99df884d82dddcf21c889b"        # the study that is dealt
MEASURED: Final = "a5558f9c4fc1f028983c2952829f9404ea8a0f84"    # the study whose modules CAF12 measured
WHOLE: Final = HERE.parent / "caf12/recorded/whole.tsv"
WORKERS: Final = 4          # groups at once in a job: GitHub's machine for a public repository has 4 processors
SETUP: Final = 350.0        # seconds of each job before its groups: the toolchain 60 (doc/trace/CA0.md), the sources 290 (caf6/recorded/times.txt)
NUMBERS: Final = (3, 5)
WEIGHTS: Final = (0.0, 10.0, 30.0, 100.0)       # seconds of delay that a GB more in a job's bound is worth
SEEDS: Final = 200

Group = str
Job = NewType("Job", int)
Dealing = Mapping[Group, Job]
NoVerdict = replay.NoVerdict


def need(condition: bool, what: str) -> None:
    if not condition:
        raise NoVerdict(what)


# --- What is known of a group -------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Known:
    value: float


@dataclass(frozen=True)
class Unknown:
    why: str


Figure = Known | Unknown


@dataclass(frozen=True)
class Finished:
    value: float


@dataclass(frozen=True)
class Cancelled:
    after: float        # it says nothing of the whole


Sample = Finished | Cancelled


def settle(samples: Iterable[Sample]) -> Figure:
    """The median of the runs that finished. A cancelled run is no short one, and no run at all is no zero."""
    listed = list(samples)
    done = [s.value for s in listed if isinstance(s, Finished)]
    return Known(statistics.median(done)) if done else Unknown("cancelled" if listed else "never run")


Whole = tuple[float, ...] | Unknown


def whole(figures: Mapping[str, Figure]) -> Whole:
    """All of them, or none: a sum or a maximum that passes over an unknown figure would be too low and look known."""
    missing = [m for m, f in figures.items() if isinstance(f, Unknown)]
    return Unknown(f"not measured: {' '.join(sorted(missing))}") if missing else tuple(f.value for f in figures.values() if isinstance(f, Known))


@dataclass(frozen=True)
class Info:
    files: int
    seconds: Figure
    mb: Figure          # of its largest process


Study = Mapping[Group, Info]


def guess(study: Study) -> float:
    """For a group without a time: the median of the others."""
    known = [i.seconds.value for i in study.values() if isinstance(i.seconds, Known)]
    need(bool(known), "no group has a time")
    return statistics.median(known)


def estimates(study: Study) -> dict[Group, float]:
    return {g: i.seconds.value if isinstance(i.seconds, Known) else guess(study) for g, i in study.items()}


# --- Dealing -------------------------------------------------------------------------------------------------------------------

def in_turn(study: Study, jobs: int) -> Dealing:
    need(jobs > 0, "no job")
    return {g: Job(i % jobs) for i, g in enumerate(assign.in_order(study))}


def bound(study: Study, groups: Iterable[Group], workers: int = WORKERS) -> float:
    """MB that no order of these groups can exceed, as far as their peaks are known: the largest, one for each worker."""
    return sum(sorted((i.mb.value for g in groups if isinstance((i := study[g]).mb, Known)), reverse=True)[:workers])


def balanced(study: Study, jobs: int, weight: float, workers: int = WORKERS) -> Dealing:
    """The longest first, names decide between equals. Each goes where it costs least: the job's work after it, shared by the
    workers, and `weight` seconds for each GB of the job's bound after it. The first of equal jobs gets it. A group whose
    memory is unknown adds nothing to the bound: that is what `Memory.unknown` counts."""
    need(jobs > 0, "no job")
    seconds, held = estimates(study), [list[Group]() for _ in range(jobs)]

    def cost(j: int, g: Group) -> float:
        after = [*held[j], g]
        return sum(seconds[x] for x in after) / workers + weight * bound(study, after, workers) / 1000
    for g in sorted(study, key=lambda g: (-seconds[g], g.encode())):
        held[min(range(jobs), key=lambda j: (cost(j, g), j))].append(g)
    return {g: Job(j) for j, groups in enumerate(held) for g in groups}


Deal = Callable[[Study, int], Dealing]


def balanced_by(weight: float) -> Deal:
    return lambda study, jobs: balanced(study, jobs, weight)


@cache
def bash_order(groups: frozenset[Group]) -> tuple[Group, ...]:
    """That of a bash array's keys."""
    return tuple(g for g in replay.started({assign.BESIDE: "modules", **{g: "modules" for g in groups}}) if g != assign.BESIDE)


def script_order(study: Study) -> Sequence[Group]:
    return bash_order(frozenset(study))


def longest_first(study: Study) -> Sequence[Group]:
    seconds = estimates(study)
    return sorted(study, key=lambda g: (-seconds[g], g.encode()))


@dataclass(frozen=True)
class Way:
    deal: Deal
    order: Callable[[Study], Sequence[Group]]


CHOSEN: Final = 10.0
TODAY: Final = "in turn, script's order"
WAYS: Final[Mapping[str, Way]] = {TODAY: Way(in_turn, script_order), "in turn, longest first": Way(in_turn, longest_first),
                                  "balanced, script's order": Way(balanced_by(CHOSEN), script_order), "balanced, longest first": Way(balanced_by(CHOSEN), longest_first)}


def faults(files: Mapping[Group, Sequence[str]], checked: Sequence[Sequence[str]]) -> list[str]:
    """Every file belongs to one job, once."""
    want, count = {f for fs in files.values() for f in fs}, Counter(f for job in checked for f in job)
    return ([f"left out: {f}" for f in sorted(want - set(count))] + [f"twice: {f}" for f in sorted(count) if count[f] > 1]
            + [f"not of the study: {f}" for f in sorted(set(count) - want)])


def moved(study: Study, old: Dealing, new: Dealing) -> int:
    return sum(study[g].files for g in old if g in new and old[g] != new[g])


# --- What a dealing costs ---------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Memory:
    """MB of the known groups. With `unknown` ones in the job each figure is a lower bound."""
    alone: float        # the largest process by itself
    together: float     # the groups that run at one moment, each at its largest
    any_order: float
    unknown: int


@dataclass(frozen=True)
class Outcome:
    jobs: tuple[float, ...]     # seconds of each, with the setup
    memory: Memory              # the largest figure of any job; `unknown` over all jobs

    @property
    def critical(self) -> float:
        return max(self.jobs)

    @property
    def runner(self) -> float:
        return sum(self.jobs)


def spans(order: Iterable[Group], seconds: Mapping[Group, float], workers: int = WORKERS) -> list[tuple[Group, float, float]]:
    """`xargs -P`: the next group starts as soon as one ends."""
    free, found = [0.0] * workers, list[tuple[Group, float, float]]()
    for g in order:
        begin = min(free)
        free[free.index(begin)] = begin + seconds[g]
        found.append((g, begin, begin + seconds[g]))
    return found


def outcome(study: Study, dealing: Dealing, jobs: int, truth: Mapping[Group, float], order: Sequence[Group]) -> Outcome:
    """`truth`: how long each group really takes, which the dealing didn't know."""
    ends, alone, together, any_order = list[float](), 0.0, 0.0, 0.0
    for j in range(jobs):
        runs = spans([g for g in order if dealing[g] == j], truth)
        ends.append(SETUP + max((e for _, _, e in runs), default=0.0))
        alone = max(alone, bound(study, [g for g, _, _ in runs], 1))
        together = max([together, *(bound(study, [g for g, b, e in runs if b <= at < e]) for _, at, _ in runs)])
        any_order = max(any_order, bound(study, [g for g, _, _ in runs]))
    return Outcome(tuple(ends), Memory(alone, together, any_order, sum(isinstance(i.mb, Unknown) for i in study.values())))


def least(truth: Mapping[Group, float], jobs: int) -> float:
    """No dealing and no order can end sooner."""
    return SETUP + max(max(truth.values()), sum(truth.values()) / (jobs * WORKERS))


# --- The study at BASE and its landed records ------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Landed:
    files: Mapping[Group, tuple[str, ...]]
    study: Study
    factors: tuple[float, float, float]         # seconds for a second of its own modules, for one of others' modules, and for a file
    ratios: tuple[float, ...]                   # measured by estimated, of CAF6's groups


def solve(rows: Sequence[tuple[float, float, float]], values: Sequence[float]) -> tuple[float, float, float]:
    """Least squares, by the normal equations."""
    m = [[sum(r[i] * r[j] for r in rows) for j in range(3)] + [sum(r[i] * v for r, v in zip(rows, values, strict=True))] for i in range(3)]
    for i in range(3):
        need(abs(m[i][i]) > 1e-9, "the records don't determine the estimate")
        m[i] = [x / m[i][i] for x in m[i]]
        for k in range(3):
            if k != i:
                m[k] = [x - m[k][i] * y for x, y in zip(m[k], m[i], strict=True)]
    return m[0][3], m[1][3], m[2][3]


def same_files(old: str, new: str) -> Callable[[str], bool]:
    r = subprocess.run(["git", "-C", str(replay.REPO), "diff", "--name-only", old, new, "--", "agda/src", "agda/clients"], capture_output=True, text=True)
    need(r.returncode == 0, r.stderr.strip())
    changed = {f.removeprefix("agda/") for f in r.stdout.splitlines()}
    return lambda path: path not in changed


@cache
def landed() -> Landed:
    with tempfile.TemporaryDirectory() as d:
        tree = replay.tree_at(BASE, Path(d))
        roots = [r for r in replay.roots_in(tree) if r.group != assign.BESIDE]
        beside = assign.again(replay.roots_in(tree), replay.texts_in(tree, replay.roots_in(tree)))
    seconds, peak = dict[str, list[Sample]](), dict[str, list[Sample]]()
    with WHOLE.open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            kind: Callable[[float], Sample] = Finished if r["result"] == "accepted" else Cancelled
            seconds.setdefault(r["module"], []).append(kind(float(r["processor"])))
            peak.setdefault(r["module"], []).append(kind(float(r["peak MB"])))
    files, unchanged = dict[Group, tuple[str, ...]](), same_files(MEASURED, BASE)
    for g in assign.in_order(r.group for r in roots):
        files[g] = tuple(r.path for r in roots if r.group == g)
    path_of = {assign.module_name(r.path): r.path for r in roots if r.kind == "accepted"}
    own = {g: {assign.module_name(r.path): r.path for r in roots if r.group == g and r.kind == "accepted"} for g in files}

    def figures(records: Mapping[str, Sequence[Sample]], modules: Iterable[str]) -> Whole:
        return whole({m: settle(records.get(m, ())) if m not in path_of or unchanged(path_of[m]) else Unknown("changed") for m in modules})

    def parts(g: Group) -> tuple[float, float, float] | Unknown:
        """Its own modules, other groups' modules that it checks again, and its files."""
        mine, others = figures(seconds, own[g]), figures(seconds, beside[g])
        if isinstance(mine, Unknown):
            return mine
        if isinstance(others, Unknown):
            return Unknown(f"of other groups: {others.why}")
        return sum(mine), sum(others), float(len(files[g]))

    measured = replay.costs()
    known = {g: p for g in files if not isinstance(p := parts(g), Unknown)}
    both = [g for g in known if g in measured]
    a, b, c = solve([known[g] for g in both], [measured[g].all for g in both])

    def info(g: Group) -> Info:
        p = parts(g)
        if isinstance(p, Unknown):
            return Info(len(files[g]), p, p)
        peaks = figures(peak, [*own[g], *beside[g]])
        mb = peaks if isinstance(peaks, Unknown) else Known(max(peaks)) if peaks else Unknown("only refusals")
        return Info(len(files[g]), Known(max(0.1, a * p[0] + b * p[1] + c * p[2])), mb)
    study = {g: info(g) for g in files}
    return Landed(files, study, (a, b, c), tuple(measured[g].all / t.value for g in both if isinstance(t := study[g].seconds, Known)))


# --- Reports ---------------------------------------------------------------------------------------------------------------------------

def report(checks: Iterable[tuple[str, bool]]) -> int:
    listed = list(checks)
    for what, ok in listed:
        print(f"{'ok  ' if ok else 'FAIL'}    {what}")
    print(f"{sum(ok for _, ok in listed)} of {len(listed)} as expected")
    return 0 if listed and all(ok for _, ok in listed) else 1


def spread(values: Iterable[float]) -> str:
    v = sorted(values)
    return f"{v[0]:.0f} to {v[-1]:.0f}, median {statistics.median(v):.0f}"


def estimate() -> int:
    here = landed()
    known = {g: i.seconds.value for g, i in here.study.items() if isinstance(i.seconds, Known)}
    a, b, c = here.factors
    print(f"The study at {BASE[:8]}: {len(here.study)} groups, {sum(len(f) for f in here.files.values())} files, without the files beside the directories.")
    print(f"Fitted to CAF6's {len(here.ratios)} groups: {a:.2f} times the seconds of its own modules, {b:.2f} times those of other groups' modules, {c:.2f} s for each file.")
    r = sorted(here.ratios)
    print(f"Measured by estimated, for these groups: {r[0]:.2f} to {r[-1]:.2f}, median {statistics.median(r):.2f}; a tenth below {r[len(r) // 10]:.2f}, a tenth above {r[-1 - len(r) // 10]:.2f}.")
    print(f"{len(known)} groups have an estimate, {sum(known.values()):.0f} s of work; {len(here.study) - len(known)} have none and get the median, {guess(here.study):.0f} s:")
    for g, i in here.study.items():
        if isinstance(i.seconds, Unknown):
            print(f"  {g}, {i.seconds.why}")
    print("The longest: " + ", ".join(f"{g} {s:.0f}" for g, s in sorted(known.items(), key=lambda x: -x[1])[:6]))
    print("The largest: " + ", ".join(f"{g} {m:.0f} MB" for g, m in sorted(((g, i.mb.value) for g, i in here.study.items() if isinstance(i.mb, Known)), key=lambda x: -x[1])[:6]))
    return 0


def places(study: Study) -> list[str]:
    return ["AA"] + [g + "~" for g in assign.in_order(study)]


def compare() -> int:
    here = landed()
    study, truth = here.study, estimates(here.study)
    print("## If the estimates were right: seconds with the setup, and MB")
    print("jobs\tway\torder in a job\teach job\tslowest\tleast possible\tall jobs\tone process\tat one moment\tany order\tgroups of unknown memory")
    trials: list[tuple[str, Deal]] = [("in turn", in_turn), *((f"balanced, {w:.0f} s/GB", balanced_by(w)) for w in WEIGHTS)]
    for k in NUMBERS:
        for name, deal in trials:
            for how, order in (("script's", script_order), ("longest first", longest_first)):
                o = outcome(study, deal(study, k), k, truth, order(study))
                print(f"{k}\t{name}\t{how}\t{' '.join(f'{s:.0f}' for s in o.jobs)}\t{o.critical:.0f}\t{least(truth, k):.0f}\t{o.runner:.0f}\t{o.memory.alone:.0f}\t{o.memory.together:.0f}\t{o.memory.any_order:.0f}\t{o.memory.unknown}")
    print(f"From here on, balanced means {CHOSEN:.0f} s/GB.\n")

    print(f"## Synthetic: the times differ from the estimates as CAF6's did, {SEEDS} draws")
    print("jobs\tway\tslowest\ta tenth above\tall jobs\tsooner than today's way")
    for k in NUMBERS:
        plans = {name: (way.deal(study, k), way.order(study)) for name, way in WAYS.items()}
        slow = {name: list[Outcome]() for name in WAYS}
        for seed in range(SEEDS):
            draw = random.Random(seed)
            real = {g: truth[g] * draw.choice(here.ratios) for g in assign.in_order(study)}
            for name in WAYS:
                dealing, starts = plans[name]
                slow[name].append(outcome(study, dealing, k, real, starts))
        for name, os in slow.items():
            c = sorted(o.critical for o in os)
            wins = sum(o.critical < p.critical for o, p in zip(os, slow[TODAY], strict=True))
            print(f"{k}\t{name}\t{spread(c)}\t{c[-1 - len(c) // 10]:.0f}\t{spread(o.runner for o in os)}\t{wins if name != TODAY else '-'}")
    print()

    def over(title: str, cases: Sequence[tuple[Study, Mapping[Group, float]]]) -> None:
        print(f"## {title}: {len(cases)} cases")
        print("jobs\tway\tslowest\tany order, MB\tfiles that change their job")
        for k in NUMBERS:
            for name, way in WAYS.items():
                old, rows = way.deal(study, k), list[tuple[Outcome, int]]()
                for s, real in cases:
                    new = way.deal(s, k)
                    rows.append((outcome(s, new, k, real, way.order(s)), moved(study, old, new)))
                print(f"{k}\t{name}\t{spread(o.critical for o, _ in rows)}\t{spread(o.memory.any_order for o, _ in rows)}\t{spread(m for _, m in rows)}")
        print()

    files = round(statistics.median(i.files for i in study.values()))
    fresh, slow_known = Info(files, Unknown("new"), Unknown("new")), Info(files, Known(600.0), Known(6000.0))
    over("Synthetic: one new directory, whose time and memory nobody knows, at each place; it takes the median", [({**study, p: fresh}, {**truth, p: guess(study)}) for p in places(study)])
    over("Synthetic: one slow directory of 600 s and 6000 MB at each place, known as such", [({**study, p: slow_known}, {**truth, p: 600.0}) for p in places(study)])
    over("Synthetic: the same, but nobody knows it yet; MB without it", [({**study, p: fresh}, {**truth, p: 600.0}) for p in places(study)])
    over("One directory whose records are lost, each in turn", [({**study, g: Info(study[g].files, Unknown("cancelled"), Unknown("cancelled"))}, truth) for g in study])
    print("Files change their job in the last one only because an estimate changed: no file was added.")
    return 0


def refuses(act: Callable[[], object]) -> bool:
    try:
        act()
    except NoVerdict:
        return True
    return False


def make(**seconds: float | None) -> Study:
    return {g: Info(1, Unknown("-") if s is None else Known(s), Unknown("-")) for g, s in seconds.items()}


def rules() -> int:
    plain = make(A=8, B=1, C=7, D=2, E=6, F=3)
    big = {"A": Info(1, Known(9), Known(4000)), "B": Info(1, Known(8), Known(1000)), "C": Info(1, Known(7), Known(4000)), "D": Info(1, Known(6), Unknown("-"))}
    here = landed()
    heavy = {"A": Info(1, Known(9), Known(4000)), "B": Info(1, Known(20), Known(1000)), "C": Info(1, Known(7), Known(4000))}
    deals: Mapping[str, Deal] = {"in turn": in_turn, "balanced": balanced_by(CHOSEN)}
    split = {(name, k): deal(here.study, k) for name, deal in deals.items() for k in NUMBERS}
    today = {(name, k): outcome(here.study, way.deal(here.study, k), k, estimates(here.study), way.order(here.study)) for name, way in WAYS.items() for k in NUMBERS}

    def checked(name: str, k: int) -> list[list[str]]:
        return [[f for g, fs in here.files.items() if split[name, k][g] == j for f in fs] for j in range(k)]
    third = checked("balanced", 3)
    alternate = {g: 0 if p == "studies1" else 1 for g, p in assign.alternate(here.study).items() if g != assign.BESIDE}
    shuffled = dict(sorted(here.study.items(), key=lambda x: x[0][::-1]))
    return report([
        ("records: the median of the runs that finished", settle([Finished(3), Cancelled(1), Finished(5)]) == Known(4)),
        ("records: only a cancelled run gives no time", settle([Cancelled(1)]) == Unknown("cancelled")),
        ("records: no run gives no time", settle([]) == Unknown("never run")),
        ("records: one unknown figure makes the whole unknown", whole({"A": Known(1), "B": Unknown("-")}) == Unknown("not measured: B") and whole({"A": Known(1), "B": Known(2)}) == (1, 2)),
        ("records: a group that checks an unmeasured module of another group is unknown", all(isinstance(f, Unknown) for g in ("CA20F", "CA21L", "CA22L") for f in (here.study[g].seconds, here.study[g].mb))),
        ("estimates: a group without a time gets the median of the others", estimates(make(A=1, B=None, C=5, D=9)) == {"A": 1, "B": 5, "C": 5, "D": 9}),
        ("estimates: none if no group has a time", refuses(lambda: estimates(make(A=None)))),
        ("in turn: by the names' bytes", in_turn(make(b=1, B=1, a=1, A=1), 3) == {"A": 0, "B": 1, "a": 2, "b": 0}),
        ("in turn: with two jobs it is CAF6's model of the script", in_turn(here.study, 2) == alternate),
        ("balanced: the longest first, to the job that is ready soonest", balanced(plain, 2, 0, 1) == {"A": 0, "C": 1, "E": 1, "F": 0, "D": 0, "B": 0}),
        ("balanced: names decide between equal times", balanced(make(B=1, A=1, C=1), 2, 0) == {"A": 0, "B": 1, "C": 0}),
        ("balanced: without a penalty two large groups can meet", balanced(heavy, 2, 0, 2) == {"B": 0, "A": 1, "C": 1}),
        ("balanced: a penalty separates them", balanced(heavy, 2, 10, 2) == {"B": 0, "A": 1, "C": 0}),
        ("balanced: a group of unknown memory gets no penalty", bound(big, ["A", "D"]) == 4000 and outcome(big, balanced(big, 2, 5), 2, estimates(big), list(big)).memory.unknown == 1),
        ("both: the order in which the groups are listed doesn't matter", all(deal(shuffled, k) == split[name, k] for name, deal in deals.items() for k in NUMBERS)),
        ("both: no job to deal to", all(refuses(partial(deal, plain, 0)) for deal in deals.values())),
        ("the order: the longest first, names between equals", longest_first(make(C=2, A=2, B=9)) == ["B", "A", "C"]),
        ("the order: the script's has each group once", sorted(script_order(here.study)) == sorted(here.study)),
        *((f"{name}, {k} jobs: each of {sum(len(f) for f in here.files.values())} files once", faults(here.files, checked(name, k)) == []) for name, k in split),
        ("a job is missing: its files are named", len(faults(here.files, third[:2])) == len(third[2]) > 0),
        ("a file in two jobs is named", faults(here.files, [*third, third[0][:1]]) == [f"twice: {third[0][0]}"]),
        ("a file of no study is named", faults(here.files, [*third, ["clients/none.agda"]]) == ["not of the study: clients/none.agda"]),
        ("the clock: the next starts when one ends", spans("ABC", {"A": 4, "B": 1, "C": 2}, 2) == [("A", 0, 4), ("B", 0, 1), ("C", 1, 3)]),
        ("the cost: setup in each job, an empty one too", outcome(make(A=5), {"A": Job(0)}, 3, {"A": 5}, ["A"]).jobs == (SETUP + 5, SETUP, SETUP)),
        ("the cost: no way beats the least possible", all(o.critical >= least(estimates(here.study), k) for (_, k), o in today.items())),
        ("memory: one process, at one moment, any order: each at most the next", all(o.memory.alone <= o.memory.together <= o.memory.any_order for o in today.values())),
        ("least squares: exact on exact data", all(math.isclose(x, y) for x, y in zip(solve([(1, 0, 1), (0, 1, 1), (1, 1, 3), (2, 1, 1)], [5, 6, 14, 10]), (2, 3, 3)))),
    ])


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "estimate": estimate, "compare": compare}
    ap.add_argument("command", choices=commands)
    try:
        return commands[ap.parse_args().command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
