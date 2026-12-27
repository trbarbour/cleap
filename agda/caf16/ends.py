#!/usr/bin/env python3
"""What the five study jobs did to a whole CI run, from GitHub's own times (step CAF16; doc/reports/REPORT-CAF16.md).

    ends.py rules              the analysis on small made-up runs with known answers
    ends.py runs               what was recorded, what is left out of the comparison and why
    ends.py compare            three jobs against five at like sizes, the growth of the study, and CAF14's and CAF15's figures
    ends.py wait               how many jobs ran at once, who waited, and a replay of the queue with other numbers of jobs
    ends.py read RUNS JOBS LOGS   makes recorded/*.tsv from what `gh api` fetched (the report says how)

Nothing here asks GitHub, runs Agda or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import heapq
import json
import math
import re
import statistics
import subprocess
import sys
from bisect import bisect_left
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from datetime import UTC, datetime
from pathlib import Path
from statistics import NormalDist
from typing import Final

HERE: Final = Path(__file__).resolve().parent
RECORDED: Final = HERE / "recorded"
WORKFLOW: Final = HERE.parent.parent / ".github/workflows/ci.yml"
ZERO: Final = datetime(2026, 12, 26, 12, tzinfo=UTC)    # second 0 of every recorded time
LIMIT: Final = 1800                                     # seconds for a study job, `timeout-minutes: 30`
NEAR: Final = 25                                        # files by which runs of like size may differ
LONG: Final = 60                                        # seconds: a longer wait isn't the ordinary start of a machine
VERDICT: Final = "all green"

# Which jobs of ci.yml wait for which. `rules` holds it to the workflow.
NEEDS: Final[Mapping[str, tuple[str, ...]]] = {
    "changes": (), "scripts": (), "build": ("changes",), "audit": ("changes", "build"), "imports": ("changes", "build"),
    "self-test": ("changes", "build"), "agda": ("changes",), "agda-roots": ("changes",), "agda-verdict": ("changes", "agda-roots"),
    VERDICT: ("changes", "build", "audit", "imports", "self-test", "agda", "agda-roots", "agda-verdict", "scripts")}


class NoVerdict(Exception):
    pass


def need(condition: bool, what: str) -> None:
    if not condition:
        raise NoVerdict(what)


# --- One run ------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Job:
    """One job of one attempt that GitHub gave a machine, or was to give one. Skipped jobs are not recorded."""
    name: str
    attempt: int
    created: int
    started: int | None     # None: GitHub has no time
    ended: int | None
    result: str             # GitHub's conclusion, or "" if there is none yet

    @property
    def kind(self) -> str:
        """Its key in the workflow: `agda (studies1)` is an `agda`."""
        return self.name.split(" (")[0]

    @property
    def study(self) -> bool:
        return self.name.startswith("agda (studies")

    @property
    def copied(self) -> bool:
        """When only failed jobs run again, GitHub lists the others under the new attempt too, with their old times."""
        return self.attempt > 1 and self.started is not None and self.started < self.created

    @property
    def seconds(self) -> int:
        need(self.started is not None and self.ended is not None, f"{self.name}: no times")
        assert self.started is not None and self.ended is not None
        need(self.started <= self.ended, f"{self.name} ends before it starts")
        return self.ended - self.started


@dataclass(frozen=True)
class Run:
    run: str
    workflow: str
    source: str             # main, landing (a batch), change (any other branch)
    created: int
    done: bool
    jobs: tuple[Job, ...]   # in any order
    head: str = ""          # the commit that was pushed
    landed: str = ""        # of a run of main: the head of the landing that it merged

    @property
    def attempts(self) -> int:
        return max((j.attempt for j in self.jobs), default=1)

    @property
    def studies(self) -> int:
        return len({j.name for j in self.jobs if j.study})


def used(run: Run) -> list[Job]:
    """The jobs that took a machine, each once."""
    return [j for j in run.jobs if not j.copied and j.started is not None]


def runner_seconds(run: Run) -> int:
    return sum(j.seconds for j in used(run))


def unfit(run: Run) -> str | None:
    """Why the run says nothing about the time of an ordinary run, or None."""
    if not run.done or any(j.started is None or j.ended is None for j in run.jobs):
        return "not finished"
    if run.attempts > 1:
        return "run again"
    if any(j.result == "cancelled" for j in run.jobs):
        return "cancelled"
    if any(j.result != "success" for j in run.jobs):
        return "failed"
    if VERDICT not in {j.name for j in run.jobs}:
        return "no verdict"
    return None


@dataclass(frozen=True)
class Leg:
    """A job on the path that decided when the run ended: how long it waited for a machine, and how long it ran."""
    name: str
    wait: int
    work: int


def before(run: Run, job: Job) -> tuple[int, Job | None]:
    """When the job could start: when the last of the jobs that it needs ended. That one too, if it needs any."""
    needed = [j for j in run.jobs if j.kind in NEEDS[job.kind]]
    if not needed:
        return run.created, None
    last = max(needed, key=lambda j: (j.ended or 0, j.name))
    assert last.ended is not None
    return last.ended, last


def wait(run: Run, job: Job) -> int:
    """Seconds without a machine. The time that a job must wait for other jobs isn't in it."""
    assert job.started is not None
    return job.started - before(run, job)[0]


def path(run: Run) -> tuple[Leg, ...]:
    """The jobs that decided when the run ended, first to last."""
    why = unfit(run)
    need(why is None, f"run {run.run}: {why}")
    at: Job | None = next(j for j in run.jobs if j.name == VERDICT)
    legs = list[Leg]()
    while at is not None:
        legs.append(Leg(at.name, wait(run, at), at.seconds))
        at = before(run, at)[1]
    legs.reverse()
    need(sum(x.wait + x.work for x in legs) == whole(run), f"run {run.run}: the path doesn't add up")
    return tuple(legs)


def whole(run: Run) -> int:
    """From GitHub's making of the run to its verdict."""
    end = next(j.ended for j in run.jobs if j.name == VERDICT)
    assert end is not None
    return end - run.created


# --- Runs of like size --------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Figures:
    run: str
    source: str
    head: str
    landed: str
    at: int
    studies: int
    files: int
    slowest: int            # study job
    study_seconds: int
    setup: float            # of one study job: toolchain and sources, before the first group
    agda_seconds: int
    gated: int              # the longest wait of an Agda job for `changes`: created to its end
    delay: int              # the longest wait of an Agda job for a machine
    whole: int
    on_path: tuple[Leg, ...]


@dataclass(frozen=True)
class Share:
    files: int
    setup: int


def figures(run: Run, shares: Mapping[str, Share]) -> Figures:
    mine = [j for j in run.jobs if j.study]
    need({j.name for j in mine} == set(shares), f"run {run.run}: a study job has no recorded size")
    agda = [j for j in run.jobs if j.kind.startswith("agda")]
    return Figures(run.run, run.source, run.head, run.landed, run.created, run.studies, sum(s.files for s in shares.values()), max(j.seconds for j in mine),
                   sum(j.seconds for j in mine), statistics.mean(s.setup for s in shares.values()), sum(j.seconds for j in agda),
                   max(before(run, j)[0] for j in mine) - run.created, max(wait(run, j) for j in agda), whole(run), path(run))


def alike(old: Sequence[Figures], new: Sequence[Figures], within: int = NEAR) -> tuple[list[Figures], list[Figures]]:
    """The runs of both kinds that have a run of the other kind within so many files."""
    def near(x: Figures, others: Sequence[Figures]) -> bool:
        return any(abs(x.files - y.files) <= within for y in others)
    return [x for x in old if near(x, new)], [x for x in new if near(x, old)]


@dataclass(frozen=True)
class Line:
    at_zero: float
    each: float

    def __call__(self, files: float) -> float:
        return self.at_zero + self.each * files


def line(points: Sequence[tuple[float, float]]) -> Line:
    """Theil and Sen's: the median of the slopes, so a few slow machines don't bend it."""
    slopes = [(y2 - y1) / (x2 - x1) for i, (x1, y1) in enumerate(points) for x2, y2 in points[i + 1:] if x1 != x2]
    need(bool(slopes), "no line through runs of one size")
    each = statistics.median(slopes)
    return Line(statistics.median(y - each * x for x, y in points), each)


# --- Machines ------------------------------------------------------------------------------------------------------------

def at_once(spans: Iterable[tuple[int, int]]) -> dict[int, int]:
    """For how many seconds so many jobs ran at once."""
    events = sorted(e for begin, end in spans for e in ((begin, 1), (end, -1)))
    seconds, now = Counter[int](), 0
    for (t, change), (later, _) in zip(events, events[1:]):
        now += change
        seconds[now] += later - t
    return {n: s for n, s in sorted(seconds.items()) if n and s}


@dataclass(frozen=True)
class Task:
    """A job as the replay sees it: it can start `after` seconds after its run began, or when the tasks that it needs end."""
    run: str
    name: str
    kind: str
    work: int


@dataclass(frozen=True)
class Played:
    waits: Mapping[tuple[str, str], int]
    ends: Mapping[str, int]


def play(begins: Mapping[str, int], tasks: Sequence[Task], machines: int, start: int) -> Played:
    """GitHub's queue as a model: so many machines, first come first served, and `start` seconds until a machine is ready."""
    need(machines > 0, "no machine")
    of = defaultdict[str, list[Task]](list)
    for t in tasks:
        of[t.run].append(t)
    ended, left, waits = dict[tuple[str, str], int](), dict[tuple[str, str], int](), dict[tuple[str, str], int]()
    after = defaultdict[tuple[str, str], list[Task]](list)
    ready = list[tuple[int, str, str, int]]()
    for run, mine in of.items():
        for t in mine:
            needs = [n for n in mine if n.kind in NEEDS[t.kind]]
            left[run, t.name] = len(needs)
            for n in needs:
                after[run, n.name].append(t)
            if not needs:
                heapq.heappush(ready, (begins[run], run, t.name, t.work))
    free, latest = [0] * machines, dict[str, int]()
    # Tasks are served in the order in which they become ready. A task becomes ready only when one ends that was served before,
    # and no earlier than that one was ready, so the heap's order is the queue's.
    while ready:
        at, run, name, work = heapq.heappop(ready)
        begin = max(at, heapq.heappop(free)) + start
        end = begin + work
        heapq.heappush(free, end)
        waits[run, name], ended[run, name] = begin - at, end
        latest[run] = max(latest.get(run, 0), end)
        for t in after[run, name]:
            left[run, t.name] -= 1
            if left[run, t.name] == 0:
                heapq.heappush(ready, (max(ended[run, n.name] for n in of[run] if n.kind in NEEDS[t.kind]), run, t.name, t.work))
    need(len(ended) == len(tasks), "a task needs one that never ran")
    return Played(waits, {r: e - begins[r] for r, e in latest.items()})


def tasks_of(run: Run) -> list[Task]:
    return [Task(run.run, j.name, j.kind if j.kind in NEEDS else "changes", j.seconds) for j in used(run)]


def places(jobs: int) -> list[float]:
    """Where so many values from one bell curve lie at the median, the largest first (Blom)."""
    return [NormalDist().inv_cdf(1 - (i + 0.625) / (jobs + 0.25)) for i in range(jobs)]


def dealt(tasks: Sequence[Task], jobs: int, setup: int) -> list[Task]:
    """The same runs with another number of study jobs. The files' own work stays and each job pays the setup. How far the jobs
    lie from their mean is taken from the run's own jobs. Relative to the mean it grows like the root of the number of jobs,
    since a job of more directories is closer to the mean."""
    out, studies = list[Task](), defaultdict[str, list[Task]](list)
    for t in tasks:
        (studies[t.run] if t.name.startswith("agda (studies") else out).append(t)
    for run, mine in studies.items():
        if len(mine) == jobs:
            out += mine
            continue
        own = sorted((max(0, t.work - setup) for t in mine), reverse=True)
        mean, z = sum(own) / len(own), places(len(own))
        far = sum(x * y for x, y in zip(own, z, strict=True)) / sum(y * y for y in z) * math.sqrt(len(own) / jobs)
        out += [Task(run, f"agda (studies{i + 1})", "agda", round(setup + max(0.0, mean * len(own) / jobs + far * y))) for i, y in enumerate(places(jobs))]
    return out


# --- The records -----------------------------------------------------------------------------------------------------------

def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def number(text: str) -> int | None:
    return int(text) if text else None


def records() -> tuple[list[Run], dict[str, dict[str, Share]]]:
    jobs, shares = defaultdict[str, list[Job]](list), defaultdict[str, dict[str, Share]](dict)
    for r in rows("jobs.tsv"):
        jobs[r["run"]].append(Job(r["job"], int(r["attempt"]), int(r["created"]), number(r["started"]), number(r["ended"]), r["result"]))
    for r in rows("sizes.tsv"):
        shares[r["run"]][r["job"]] = Share(int(r["files"]), int(r["setup"]))
    runs = [Run(r["run"], r["workflow"], r["source"], int(r["created"]), r["status"] == "completed", tuple(jobs[r["run"]]), r["head"], r["landed"]) for r in rows("runs.tsv")]
    need(len({r.run for r in runs}) == len(runs) and set(jobs) <= {r.run for r in runs}, "the records don't fit together")
    return runs, dict(shares)


def usable() -> list[Figures]:
    """The runs with three or five study jobs that ended well, oldest first."""
    runs, shares = records()
    return sorted((figures(r, shares[r.run]) for r in runs if r.studies in (3, 5) and unfit(r) is None), key=lambda f: f.at)


def clock(at: int) -> str:
    return datetime.fromtimestamp(ZERO.timestamp() + at, UTC).strftime("%d %b %H:%M")


def spread(values: Iterable[float]) -> str:
    v = sorted(values)
    return f"{v[0]:.0f} to {v[-1]:.0f}, median {statistics.median(v):.0f}" if v else "none"


def show_runs() -> int:
    runs, _ = records()
    print(f"{len(runs)} runs from {clock(min(r.created for r in runs))} to {clock(max(r.created for r in runs))} UTC, {sum(len(r.jobs) for r in runs)} jobs that weren't skipped")
    for k in (0, 2, 3, 5):
        mine = [r for r in runs if r.studies == k]
        out = Counter(unfit(r) or "used" for r in mine) if k else Counter[str]()
        print(f"{k} study jobs: {len(mine)} runs" + (f" ({', '.join(f'{n} {w}' for w, n in sorted(out.items()))})" if k else ", Lean, documents, early builds and unfinished ones"))
    again = [r for r in runs if r.attempts > 1]
    print(f"run again: {len(again)}, with {sum(j.copied for r in again for j in r.jobs)} jobs that GitHub only copied from the attempt before; {sum(r.studies > 0 for r in again)} of these runs has study jobs")
    print(f"not finished when recorded: {sum(not r.done for r in runs)}")
    print(f"cancelled jobs: {sum(j.result == 'cancelled' for r in runs for j in r.jobs)}; their {sum(j.seconds for r in runs for j in used(r) if j.result == 'cancelled')} seconds count as machine time")
    lost = [r for r in runs if r.studies and unfit(r) in ("failed", "cancelled")]
    print(f"machine time of failed and cancelled runs with study jobs: {sum(map(runner_seconds, lost))} s of {sum(runner_seconds(r) for r in runs if r.studies and r.done)} s")
    return 0


COLUMNS: Final[tuple[tuple[str, Callable[[Figures], float]], ...]] = (
    ("files", lambda f: f.files), ("slowest study job", lambda f: f.slowest), ("study jobs together", lambda f: f.study_seconds),
    ("setup of one study job", lambda f: f.setup), ("all Agda jobs together", lambda f: f.agda_seconds),
    ("until `changes` lets the study jobs go", lambda f: f.gated), ("longest wait of an Agda job for a machine", lambda f: f.delay),
    ("waiting on the deciding path", lambda f: sum(x.wait for x in f.on_path)), ("whole run", lambda f: f.whole),
    ("whole run without that waiting", lambda f: f.whole - sum(x.wait for x in f.on_path)))


def decider(f: Figures) -> str:
    """The longest job on the path, as a kind."""
    name = max(f.on_path, key=lambda x: x.work).name
    return "a study job" if name.startswith("agda (studies") else re.sub(r" \(.*", "", name)


def compare() -> int:
    all_ = usable()
    old, new = [f for f in all_ if f.studies == 3], [f for f in all_ if f.studies == 5]
    for title, (some, others) in ((f"## Runs that have one of the other kind within {NEAR} files", alike(old, new)), ("## All", (old, new))):
        print(f"{title}: {len(some)} with three jobs, {len(others)} with five")
        for name, what in COLUMNS:
            print(f"{name}\t{spread(map(what, some))}\t{spread(map(what, others))}")
        print()
    print("## The longest job on the deciding path")
    for k, xs in ((3, old), (5, new)):
        print(f"{k} jobs: " + ", ".join(f"{n} {w}" for w, n in Counter(map(decider, xs)).most_common()))
    print("\n## Lines through all runs: seconds at so many files")
    for name, what in (("slowest study job", lambda f: f.slowest), ("study jobs together", lambda f: f.study_seconds)):
        lines = [line([(f.files, what(f)) for f in xs]) for xs in (old, new)]
        at = 1700
        print(f"{name}: three {lines[0](at):.0f}, five {lines[1](at):.0f} at {at} files; each file more adds {lines[0].each:.2f} and {lines[1].each:.2f}")
    slow = line([(f.files, f.slowest) for f in new])
    ratios = sorted(f.slowest / slow(f.files) for f in new)
    print(f"a run's slowest study job against the line of five: {ratios[0]:.2f} to {ratios[-1]:.2f}")
    for k, name in ((4, "the middle half"), (10, "eight tenths")):
        print(f"  {name}: {ratios[len(ratios) // k]:.2f} to {ratios[-1 - len(ratios) // k]:.2f}")
    print("\n## The study grows: slowest study job, by size")
    for low in range(1300, 2200, 100):
        cells = [spread(f.slowest for f in xs if low <= f.files < low + 100) for xs in (old, new)]
        print(f"{low} to {low + 99}\t{cells[0]}\t{cells[1]}")
    mains = [f for f in all_ if f.source == "main"]
    print(f"main: {mains[0].files} files at {clock(mains[0].at)}, {mains[-1].files} at {clock(mains[-1].at)}: {(mains[-1].files - mains[0].files) / (mains[-1].at - mains[0].at) * 3600:.0f} an hour")
    worst = ratios[-1]
    print(f"by the line, five jobs reach {LIMIT} s at {(LIMIT - slow.at_zero) / slow.each:.0f} files, and a run as unlucky as the worst ({worst:.2f}) at {(LIMIT / worst - slow.at_zero) / slow.each:.0f}")
    print("\n## The same files again: the slowest study job in a landing and in the run of main that merged it")
    pairs = twins(all_)
    for a, b in pairs:
        print(f"{a.studies} jobs, {a.files} files\t{a.source} {a.slowest}\t{b.source} {b.slowest}\t{abs(a.slowest - b.slowest)}")
    gaps = [abs(a.slowest - b.slowest) for a, b in pairs]
    print(f"{len(pairs)} pairs: {spread(gaps)}")
    print("\n## Predictions")
    x, y = alike(old, new)
    print(f"CAF14: slowest -338 s (29%), study jobs together +660 s (20%). Here, like sizes: {statistics.median(f.slowest for f in y) - statistics.median(f.slowest for f in x):+.0f} s, {statistics.median(f.study_seconds for f in y) - statistics.median(f.study_seconds for f in x):+.0f} s")
    for gain in (51, 87):
        print(f"CAF15's best gain with five jobs, {gain} s {'with times from GitHub' if gain == 51 else 'by estimates'}: {sum(g > gain for g in gaps)} of {len(gaps)} pairs of the same files differ by more")
    return 0


def twins(xs: Sequence[Figures]) -> list[tuple[Figures, Figures]]:
    """A landing and the run of `main` that merged it: the same files, tested twice."""
    tried = {x.head: x for x in xs if x.source == "landing"}
    return [(tried[m.landed], m) for m in xs if m.source == "main" and m.landed in tried and tried[m.landed].files == m.files]


def show_wait() -> int:
    runs, _ = records()
    done = [r for r in runs if r.done and all(j.ended is not None for j in r.jobs)]
    busy = at_once((j.started, j.ended) for r in done for j in used(r) if j.started is not None and j.ended is not None)
    top = max(busy)
    print(f"At most {top} jobs ran at once. Seconds with so many: " + ", ".join(f"{n}: {busy.get(n, 0)}" for n in range(top - 5, top + 1)))
    fit = [r for r in done if r.workflow == "CI" and unfit(r) is None]
    waits = [(r, j, wait(r, j)) for r in fit for j in r.jobs]
    print(f"{len(waits)} jobs of {len(fit)} CI runs: wait for a machine {spread(w for *_, w in waits)}; {sum(w > LONG for *_, w in waits)} waited longer than {LONG} s")
    lag = [j.created - before(r, j)[0] for r, j, _ in waits]
    print(f"GitHub lists a job {min(lag)} to {max(lag)} s after the last job that it needs has ended, so the needs are right")
    starts = sorted(j.started or 0 for r in done for j in used(r))
    ends = sorted((j.ended or 0) for r in done for j in used(r))

    def running(t: int) -> int:
        """Just before second t."""
        return bisect_left(starts, t) - bisect_left(ends, t)
    late = [running(j.started or 0) for _, j, w in waits if w > LONG]
    print(f"when one of these started, {spread(late)} others ran; at least {top - 5} for {sum(n >= top - 5 for n in late)} of {len(late)}")
    print("\n## By the number of study jobs: runs with an Agda job that waited longer than a minute, and the delay on the deciding path")
    for k in (2, 3, 5):
        mine = [r for r in fit if r.studies == k]
        delay = [max(wait(r, j) for j in r.jobs if j.kind.startswith("agda")) for r in mine]
        on = [sum(x.wait for x in path(r)) for r in mine]
        print(f"{k}\t{sum(d > LONG for d in delay)} of {len(mine)} runs\tlongest wait {spread(delay)}\ton the path {spread(on)}\tmean {statistics.mean(on):.0f}")

    print("\n## The queue replayed: all recorded jobs at their recorded times, with this many machines")
    began = {r.run: r.created for r in done if r.attempts == 1}
    tasks = [t for r in done if r.attempts == 1 for t in tasks_of(r)]
    real = {r.run: whole(r) for r in fit if r.studies}
    start = round(statistics.median(w for *_, w in waits))
    fives = {r.run for r in fit if r.studies == 5}
    model = play(began, tasks, top, start)
    model_long, real_long = sum(w > LONG for w in model.waits.values()), sum(w > LONG for *_, w in waits)
    print(f"as it was, {top} machines, {start} s to get one: whole run, model by record, for {len(real)} runs with study jobs: median {statistics.median(model.ends[r] / real[r] for r in real):.2f}, {min(model.ends[r] / real[r] for r in real):.2f} to {max(model.ends[r] / real[r] for r in real):.2f}; {model_long} jobs wait longer than {LONG} s, {real_long} did")
    old = [f for f in usable() if f.studies == 3]
    new_line = line([(f.files, f.slowest) for f in usable() if f.studies == 5])
    names = {f.run for f in old}
    as_five = [t for t in dealt([t for t in tasks if t.run in names], 5, 261) if t.name.startswith("agda (studies")]
    said = [max(t.work for t in as_five if t.run == f.run) / new_line(f.files) for f in old if f.files > 1580]
    print(f"the {len(said)} runs with three jobs and more than 1,580 files, dealt to five by the model: the slowest job is {statistics.median(said):.2f} times what the line of the real five says (median)")
    setup = round(statistics.median(s.setup for r in fives for s in records()[1][r].values()))
    print(f"study jobs changed in the {len(fives)} runs that had five, {setup} s of setup in each job:")
    print(f"study jobs\tslowest study job\truns with one over {LIMIT} s\twhole run\ta tenth longer than\tmean\tstudy jobs together\tthe hours of 06:00 to 08:00")
    crowd = {r.run for r in fit if r.run in fives and clock(r.created) >= "27 Dec 06:00" and clock(r.created) < "27 Dec 08:00"}
    fixed = [t for t in tasks if t.run not in fives]
    five_tasks = [t for t in tasks if t.run in fives]
    for k in (3, 4, 5, 6, 8):
        changed = dealt(five_tasks, k, setup)
        got = play(began, [*fixed, *changed], top, start)
        ends_ = sorted(got.ends[r] for r in fives)
        study = [t for t in changed if t.name.startswith("agda (studies")]
        slowest = [max(t.work for t in study if t.run == r) for r in fives]
        print(f"{k}\t{statistics.median(slowest):.0f}\t{sum(x > LIMIT for x in slowest)}\t{statistics.median(ends_):.0f}\t{ends_[-1 - len(ends_) // 10]}\t{statistics.mean(ends_):.0f}\t{sum(t.work for t in study) / len(fives):.0f}\t{statistics.median(got.ends[r] for r in crowd):.0f}")
    print(f"recorded\t\t\t{statistics.median(real[r] for r in fives):.0f}\t{sorted(real[r] for r in fives)[-1 - len(fives) // 10]}\t{statistics.mean(real[r] for r in fives):.0f}\t\t{statistics.median(real[r] for r in crowd):.0f} ({len(crowd)} runs)")
    return 0


# --- Small made-up runs -----------------------------------------------------------------------------------------------------

def refuses(act: Callable[[], object]) -> bool:
    try:
        act()
    except NoVerdict:
        return True
    return False


def report(checks: Iterable[tuple[str, bool]]) -> int:
    listed = list(checks)
    for what, ok in listed:
        print(f"{'ok  ' if ok else 'FAIL'}    {what}")
    print(f"{sum(ok for _, ok in listed)} of {len(listed)} as expected")
    return 0 if listed and all(ok for _, ok in listed) else 1


def made(*jobs: tuple[str, int, int, int], attempt: int = 1) -> tuple[Job, ...]:
    return tuple(Job(n, attempt, c, s, e, "success") for n, c, s, e in jobs)


def workflow_needs() -> dict[str, tuple[str, ...]]:
    """`needs` of each job of ci.yml, by the name that GitHub shows."""
    out, job = dict[str, tuple[str, ...]](), ""
    for text in WORKFLOW.read_text(encoding="utf-8").split("\njobs:\n")[1].splitlines():
        if m := re.fullmatch(r"  ([\w-]+):", text):
            job = VERDICT if m[1] == "all-green" else m[1]
            out[job] = ()
        elif m := re.fullmatch(r"    needs: \[?([\w, -]+)\]?", text):
            out[job] = tuple(m[1].split(", "))
    return out


def rules() -> int:
    base = made(("changes", 0, 5, 10), ("scripts", 0, 4, 70), ("agda (studies1)", 10, 17, 117), ("agda (studies2)", 10, 40, 100),
                ("agda-roots (1)", 10, 16, 90), ("agda-roots (2)", 10, 16, 96), ("agda-verdict", 96, 100, 110), (VERDICT, 117, 123, 130))
    good = Run("1", "CI", "change", 0, True, base)
    late_roots = replace(good, jobs=tuple(replace(j, started=60, ended=120) if j.name == "agda-roots (2)" else replace(j, started=125, ended=140) if j.name == "agda-verdict"
                                          else replace(j, started=146, ended=150) if j.name == VERDICT else j for j in base))
    # A study job fails and runs again: GitHub lists the others under attempt 2 with their old times.
    failed = tuple(replace(j, result="failure") if j.name in ("agda (studies2)", VERDICT) else j for j in base)
    second = (*(replace(j, attempt=2, created=200) for j in base if j.name not in ("agda (studies2)", VERDICT)),
              *made(("agda (studies2)", 200, 210, 280), (VERDICT, 280, 285, 290), attempt=2))
    again = Run("2", "CI", "change", 0, True, (*second, *failed))
    going = replace(good, run="3", done=False, jobs=tuple(replace(j, ended=None, result="") if j.name == "agda (studies1)" else j for j in base if j.name != VERDICT))
    queued = replace(going, jobs=tuple(replace(j, started=None, ended=None, result="") if j.name == "agda (studies1)" else j for j in base if j.name != VERDICT))
    stopped = replace(good, run="4", jobs=tuple(replace(j, result="cancelled") if j.name == "agda (studies2)" else j for j in base))
    shares = {"agda (studies1)": Share(10, 20), "agda (studies2)": Share(5, 30)}
    f = figures(good, shares)

    def sized(files: int, studies: int = 3, source: str = "change", at: int = 0, slowest: int = 9) -> Figures:
        return replace(f, files=files, studies=studies, source=source, at=at, slowest=slowest)

    def one(run: str, *jobs: tuple[str, int]) -> list[Task]:
        return [Task(run, n, n.split(" (")[0], w) for n, w in jobs]
    small = [*one("a", ("changes", 5), ("agda (studies1)", 100), ("agda (studies2)", 60)), *one("b", ("changes", 5), ("agda (studies1)", 50))]
    wide, narrow = play({"a": 0, "b": 1}, small, 9, 0), play({"a": 0, "b": 1}, small, 2, 0)
    both = play({"a": 0}, one("a", ("changes", 5), ("agda-roots (1)", 9), ("agda-roots (2)", 30), ("agda-verdict", 4)), 9, 2)
    study = [t for t in dealt(one("a", ("changes", 5), *((f"agda (studies{i})", 100 + 10 * i) for i in range(1, 6))), 3, 100) if t.kind == "agda"]
    backwards = replace(good, jobs=tuple(reversed(base)))
    return report([
        ("the needs are the workflow's", workflow_needs() == {k: NEEDS[k] for k in NEEDS}),
        ("a run: the whole is from its making to its verdict", whole(good) == 130),
        ("a run: waiting for `changes` isn't waiting for a machine", [wait(good, j) for j in base if j.study] == [7, 30]),
        ("a run: the path, whose parts add up", path(good) == (Leg("changes", 5, 5), Leg("agda (studies1)", 7, 100), Leg(VERDICT, 6, 7))),
        ("a run: the slowest job doesn't decide if another one starts later", [x.name for x in path(late_roots)] == ["changes", "agda-roots (2)", "agda-verdict", VERDICT] and path(late_roots)[1].wait == 50),
        ("a run: the verdict on the roots waits for the later one", wait(good, next(j for j in base if j.name == "agda-verdict")) == 4),
        ("jobs out of order: the same", path(backwards) == path(good) and figures(backwards, shares) == f and runner_seconds(backwards) == runner_seconds(good)),
        ("a retry: not in the comparison", unfit(again) == "run again" and refuses(lambda: path(again))),
        ("a retry: copied jobs take no machine, both runs of the failed one do", runner_seconds(again) == runner_seconds(good) + 70 + 5),
        ("a retry: still two study jobs", again.studies == 2),
        ("an incomplete run: not in the comparison", unfit(going) == unfit(queued) == "not finished" and refuses(lambda: path(going))),
        ("an incomplete run: no time is made up", refuses(lambda: runner_seconds(going))),
        ("an incomplete run: a job without a machine took none", runner_seconds(queued) == sum(j.seconds for j in base if j.name not in ("agda (studies1)", VERDICT))),
        ("a cancelled job: not in the comparison, but its machine time counts", unfit(stopped) == "cancelled" and runner_seconds(stopped) == runner_seconds(good)),
        ("a run without a verdict", unfit(replace(good, jobs=base[:-1])) == "no verdict"),
        ("a job that ends before it starts", refuses(lambda: Job("x", 1, 0, 5, 4, "success").seconds)),
        ("the figures", (f.files, f.slowest, f.study_seconds, f.setup, f.agda_seconds, f.gated, f.delay) == (15, 100, 160, 25, 324, 10, 30)),
        ("the figures: a job without a size", refuses(lambda: figures(good, {"agda (studies1)": Share(10, 20)}))),
        ("like sizes: only what has a neighbour", [[x.files for x in xs] for xs in alike([sized(10), sized(100)], [sized(40), sized(125), sized(126)], 25)] == [[100], [125]]),
        ("a line: one outlier doesn't bend it", line([(0, 1), (1, 3), (2, 5), (3, 99), (4, 9), (5, 11)]) == Line(1, 2)),
        ("a line: one size", refuses(lambda: line([(1, 2), (1, 3)]))),
        ("the same files twice: the landing that main merged, no other change", [(a.at, b.at) for a, b in twins([replace(sized(5, 3, s, at), head=h, landed=l) for s, at, h, l in (("landing", 1, "x", ""), ("change", 2, "y", ""), ("main", 3, "m", "x"), ("main", 4, "n", "y"), ("main", 5, "o", ""))])] == [(1, 3)]),
        ("at once", at_once([(0, 10), (5, 10), (10, 12)]) == {1: 7, 2: 5}),
        ("the queue: machines for all", dict(wide.ends) == {"a": 105, "b": 55} and set(wide.waits.values()) == {0}),
        ("the queue: two machines, first come first served", dict(narrow.ends) == {"a": 105, "b": 115} and narrow.waits["b", "agda (studies1)"] == 60),
        ("the queue: a job starts when the last one that it needs ends", dict(both.ends) == {"a": 2 + 5 + 2 + 30 + 2 + 4}),
        ("the queue: no machine", refuses(lambda: play({"a": 0}, small, 0, 0))),
        ("another number of jobs: the same work, one setup for each", len(study) == 3 and abs(sum(t.work for t in study) - (3 * 100 + 150)) <= 1),
        ("another number of jobs: evenly spread around the mean", max(t.work for t in study) + min(t.work for t in study) == 300),
        ("another number of jobs: equal ones stay equal", {t.work for t in dealt(one("a", ("agda (studies1)", 50), ("agda (studies2)", 50)), 4, 10)} == {30}),
        ("another number of jobs: the same number changes nothing", sorted(t.work for t in dealt(small[:3], 2, 10)) == [5, 60, 100]),
    ])


# --- What `gh api` fetched ---------------------------------------------------------------------------------------------------

def second(stamp: str) -> int:
    return round((datetime.fromisoformat(stamp[:19] + "+00:00") - ZERO).total_seconds())


def text(value: object) -> str:
    need(isinstance(value, str), f"{value!r} is no text")
    assert isinstance(value, str)
    return value


def read(listing: Path, jobs_dir: Path, logs: Path) -> int:
    runs, jobs, sizes = list[str](), list[str](), list[str]()
    for row in sorted((x.split("\t") for x in listing.read_text(encoding="utf-8").splitlines()), key=lambda x: int(x[1])):
        _, run, workflow, _, branch, head, *_ = row
        created, status = row[7], row[10]
        source = "main" if branch == "main" else "landing" if branch.startswith("claude/batch-") else "change"
        parents = subprocess.run(["git", "-C", str(HERE), "log", "-1", "--format=%P", head], capture_output=True, text=True, check=True).stdout.split() if branch == "main" else []
        runs.append(f"{run}\t{workflow}\t{source}\t{second(created)}\t{status}\t{head}\t{parents[1] if len(parents) == 2 else ''}")
        if status != "completed":
            continue
        answer = json.loads((jobs_dir / f"{run}.json").read_text(encoding="utf-8"))
        need(answer["total_count"] == len(answer["jobs"]), f"{run}: not all jobs")
        mine = [j for j in answer["jobs"] if j["conclusion"] != "skipped"]
        for j in sorted(mine, key=lambda j: (j["run_attempt"], j["name"])):
            times = [second(text(j[k])) if j[k] else "" for k in ("created_at", "started_at", "completed_at")]
            jobs.append("\t".join(map(str, (run, j["run_attempt"], j["name"], *times, j["conclusion"] or ""))))
            log = logs / f"{j['id']}.txt"
            if not text(j["name"]).startswith("agda (studies") or j["conclusion"] != "success" or not log.exists():
                continue
            lines = log.read_text(encoding="utf-8").splitlines()
            last = next((m for x in lines if (m := re.search(r": \d+ sources; groups .*: (\d+) files", x))), None)
            first = next((m[1] for x in lines if (m := re.match(r"\ufeff?(\S+) .*Checking .*/group-", x))), None)
            need(last is not None and first is not None, f"{run} {j['name']}: no size in the log")
            assert last is not None and first is not None
            sizes.append(f"{run}\t{j['name']}\t{last[1]}\t{second(first) - second(text(j['started_at']))}")
    RECORDED.mkdir(exist_ok=True)
    for name, head, body in (("runs", "run\tworkflow\tsource\tcreated\tstatus\thead\tlanded", runs), ("jobs", "run\tattempt\tjob\tcreated\tstarted\tended\tresult", jobs),
                             ("sizes", "run\tjob\tfiles\tsetup", sizes)):
        (RECORDED / f"{name}.tsv").write_text("\n".join([head, *body]) + "\n", encoding="utf-8")
    print(f"{len(runs)} runs, {len(jobs)} jobs, {len(sizes)} sizes")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "compare": compare, "wait": show_wait}
    for c in commands:
        sub.add_parser(c)
    r = sub.add_parser("read")
    for a in ("runs", "jobs", "logs"):
        r.add_argument(a, type=Path)
    args = ap.parse_args()
    try:
        return read(args.runs, args.jobs, args.logs) if args.command == "read" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
