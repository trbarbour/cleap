#!/usr/bin/env python3
"""Six study jobs against five, from CI runs that happened anyway (step CAF17; doc/reports/REPORT-CAF17.md).

    shards.py rules      the analysis on small made-up runs with known answers
    shards.py runs       what was collected, what is left out and why
    shards.py compare    six jobs against five at like sizes, with sample sizes and limits for the median and the tail
    shards.py groups     landings of several changes against the changes' own runs, so that no time is counted twice
    shards.py read DIR   makes recorded/*.tsv from what collect.sh put into DIR

The times of one run (waiting, the deciding path, machine time) are worked out by CAF16's landed functions. Nothing here asks
GitHub, runs Agda or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import random
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caf16"))
import ends  # noqa: E402
from ends import Job, NoVerdict, Run, clock, need, runner_seconds, second, text, unfit, wait, whole  # noqa: E402

RECORDED: Final = HERE / "recorded"
LIMIT: Final = 1800         # seconds for a study job, `timeout-minutes: 30`
SLACK: Final = 15           # GitHub needs a moment to stop a job at the limit
NEAR: Final = 25            # files by which runs of like size may differ
SURE: Final = 0.95
DRAWS: Final = 4000
PART: Final = re.compile(r" \(.*\)$")
SOURCE: Final = re.compile(r"\.agda$|\.lagda$|\.lagda\.[^/]*$")     # as agda/scripts/check.sh


# --- One study job ---------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Shard:
    """What its log says. Every study job checks the same sources first, so that time measures its machine."""
    files: int
    groups: tuple[str, ...]
    tools: int              # until Agda starts
    sources: int            # until the first group
    region: str


@dataclass(frozen=True)
class Time:
    """Seconds, between these two. A job that was stopped at the limit would have taken longer, nobody knows how much."""
    low: float
    high: float


def known(seconds: float) -> Time:
    return Time(seconds, seconds)


def at_least(seconds: float) -> Time:
    return Time(seconds, math.inf)


def stopped(job: Job) -> bool:
    """At the limit, whatever GitHub calls it. A job that somebody cancelled ends sooner."""
    return job.result in ("cancelled", "timed_out", "failure") and job.started is not None and job.ended is not None and job.seconds >= LIMIT - SLACK


def first(run: Run) -> Run:
    """Its first attempt. A job that was stopped at the limit and then started again was slow all the same."""
    return replace(run, jobs=tuple(j for j in run.jobs if j.attempt == 1))


def cut(run: Run) -> bool:
    """That the limit stopped one of its study jobs."""
    return run.done and any(j.study and stopped(j) for j in run.jobs)


def longest(run: Run) -> Time:
    mine = [j for j in run.jobs if j.study]
    if cut(run):
        return at_least(max(j.seconds for j in mine if stopped(j)))
    need(bool(mine) and all(j.result == "success" for j in mine), f"run {run.run}: a study job says nothing of its time")
    return known(max(j.seconds for j in mine))


def even(run: Run, shards: Mapping[str, Shard], sources: float) -> Time:
    """The longest study job if each had run on a machine that needs so many seconds for the sources."""
    times = [shards[j.name].tools + (j.seconds - shards[j.name].tools) * sources / shards[j.name].sources for j in run.jobs if j.study and j.result == "success"]
    return at_least(max(times, default=0)) if cut(run) else known(max(times))


def waited(run: Run) -> Time:
    """The longest wait of an Agda job for a machine."""
    return known(max(wait(run, j) for j in run.jobs if j.kind.startswith("agda") and j.started is not None))


def held(run: Run) -> Time:
    """The waiting on the path that decided when the run ended. A run that was cut has no such path."""
    return at_least(0) if cut(run) else known(sum(leg.wait for leg in ends.path(run)))


def ended(run: Run) -> Time:
    """From the run's start to a verdict on all of its work."""
    return at_least(max(j.ended or 0 for j in run.jobs) - run.created) if cut(run) else known(whole(run))


def machine(run: Run) -> Time:
    """The machine time of the Agda jobs."""
    seconds = sum(j.seconds for j in ends.used(run) if j.kind.startswith("agda"))
    return at_least(seconds) if cut(run) else known(seconds)


def parted(shards: Iterable[Shard]) -> list[str]:
    """The groups that more than one study job of a run took."""
    count = Counter(g for s in shards for g in s.groups)
    return sorted(g for g, n in count.items() if n > 1)


# --- Samples ------------------------------------------------------------------------------------------------------------------

def place(values: Iterable[float], q: float) -> float:
    """The smallest value that at least the share q doesn't exceed."""
    ordered = sorted(values)
    need(bool(ordered), "no sample")
    return ordered[max(0, math.ceil(q * len(ordered) - 1e-9) - 1)]


def quantile(times: Sequence[Time], q: float) -> Time:
    return Time(place((t.low for t in times), q), place((t.high for t in times), q))


def at_most(k: int, n: int, q: float) -> float:
    """That at most k of n draws lie below the true quantile q."""
    return sum(math.comb(n, i) * q**i * (1 - q) ** (n - i) for i in range(k + 1))


def limits(times: Sequence[Time], q: float, sure: float = SURE) -> Time:
    """Between which the true quantile lies with this certainty, whatever the distribution, if the runs are independent.
    An endless side: the sample is too small, or too much of it was cut, to give a limit there."""
    n, miss = len(times), (1 - sure) / 2
    low = max((k for k in range(1, n + 1) if at_most(k - 1, n, q) <= miss), default=0)
    high = min((k for k in range(1, n + 1) if 1 - at_most(k - 1, n, q) <= miss), default=n + 1)
    return Time(sorted(t.low for t in times)[low - 1] if low else -math.inf, sorted(t.high for t in times)[high - 1] if high <= n else math.inf)


def minus(a: Time, b: Time) -> Time:
    return Time(a.low - b.high, a.high - b.low)


def difference(old: Sequence[Time], new: Sequence[Time], q: float, sure: float = SURE) -> tuple[Time, Time]:
    """New minus old at the quantile, and the limits by drawing both samples again (4,000 times, a fixed seed)."""
    rng = random.Random(17)
    drawn = [minus(quantile(rng.choices(new, k=len(new)), q), quantile(rng.choices(old, k=len(old)), q)) for _ in range(DRAWS)]
    at = int(DRAWS * (1 - sure) / 2)
    return minus(quantile(new, q), quantile(old, q)), Time(sorted(d.low for d in drawn)[at], sorted(d.high for d in drawn)[-1 - at])


# --- Landings of several changes -------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Seen:
    """A run with study jobs, and what its commits say."""
    run: Run
    files: int | None               # of the study in the tree that was tested, by git
    shards: Mapping[str, Shard]
    changed: tuple[str, ...]        # the study directories that differ from the base
    members: tuple[str, ...]        # of a landing of several changes: their heads

    @property
    def size(self) -> int:
        need(self.files is not None, f"run {self.run.run}: no size")
        return self.files or 0


def usable(seen: Iterable[Seen]) -> list[Seen]:
    """The runs whose first attempt has all its times, or was cut at the limit. Other failures say nothing of the time."""
    return [x for x in seen if unfit(first(x.run)) is None or cut(first(x.run))]


@dataclass(frozen=True)
class Account:
    landing: str
    members: int
    found: int              # members whose own run is recorded
    once: int               # machine seconds of the landing's run
    each: int               # the same, if every member is charged with the whole run
    own: int                # machine seconds of the members' own runs
    twice: tuple[str, ...]  # studies that two members change
    astray: tuple[str, ...] # studies that the landing changes and no member, or a member and not the landing


def account(landing: Seen, seen: Sequence[Seen]) -> Account:
    own = {x.run.head: x for x in seen if x.run.source == "change"}     # the latest run of each head
    mine = [own[m] for m in landing.members if m in own]
    count = Counter(g for x in mine for g in x.changed)
    whole_ = len(mine) == len(landing.members)
    once = runner_seconds(landing.run)
    return Account(landing.run.run, len(landing.members), len(mine), once, once * len(landing.members), sum(runner_seconds(x.run) for x in mine),
                   tuple(sorted(g for g, n in count.items() if n > 1)), tuple(sorted(set(count) ^ set(landing.changed))) if whole_ else ())


# --- The records -------------------------------------------------------------------------------------------------------------------

def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def names(cell: str) -> tuple[str, ...]:
    return tuple(cell.split())


def records() -> tuple[list[Run], list[Seen]]:
    """All CI runs, and those with study jobs, oldest first."""
    jobs, shards = defaultdict[str, list[Job]](list), defaultdict[str, dict[str, Shard]](dict)
    for r in rows("jobs.tsv"):
        jobs[r["run"]].append(Job(r["job"], int(r["attempt"]), int(r["created"]), ends.number(r["started"]), ends.number(r["ended"]), r["result"]))
    for r in rows("shards.tsv"):
        shards[r["run"]][r["job"]] = Shard(int(r["files"]), names(r["groups"]), int(r["tools"]), int(r["sources"]), r["region"])
    runs, seen = list[Run](), list[Seen]()
    for r in sorted(rows("runs.tsv"), key=lambda r: (int(r["created"]), r["run"])):
        run = Run(r["run"], "CI", r["source"], int(r["created"]), r["status"] == "completed", tuple(jobs[r["run"]]), r["head"])
        runs.append(run)
        if run.studies:
            seen.append(Seen(run, ends.number(r["files"]), shards[run.run], names(r["changed"]), names(r["members"])))
    return runs, seen


def show_time(t: Time, sign: str = "") -> str:
    """One number, or two, or one and what is known of the other side."""
    if t.low == t.high:
        return f"{t.low:{sign},.0f}"
    return " to ".join(f"{x:{sign},.0f}" if math.isfinite(x) else "unknown" for x in (t.low, t.high))


def show_runs() -> int:
    runs, seen = records()
    print(f"{len(runs)} CI runs from {clock(runs[0].created)} to {clock(runs[-1].created)} UTC, {len(seen)} with study jobs")
    for k in sorted({x.run.studies for x in seen}):
        mine = [x for x in seen if x.run.studies == k]
        print(f"{k} study jobs: {len(mine)} runs ({', '.join(f'{n} {w}' for w, n in sorted(Counter('stopped at the limit' if cut(first(x.run)) else unfit(first(x.run)) or 'used' for x in mine).items()))}), {clock(mine[0].run.created)} to {clock(mine[-1].run.created)}, {min(x.size for x in usable(mine))} to {max(x.size for x in usable(mine))} files")
    print(f"runs started again: {sum(x.run.attempts > 1 for x in seen)} of {len(seen)} with study jobs, {sum(r.attempts > 1 for r in runs if not r.studies)} of the others")
    print(f"study jobs stopped at the limit of {LIMIT} s: {sum(stopped(j) for x in seen for j in x.run.jobs if j.study)} of {sum(j.study for x in seen for j in x.run.jobs)}")
    good = usable(seen)
    print(f"groups that two study jobs of a run took: {sum(len(parted(x.shards.values())) for x in good)} in {len(good)} runs")
    print("\nregion\tstudy jobs\tseconds for the sources")
    by = defaultdict[str, list[int]](list)
    for x in good:
        for s in x.shards.values():
            by[s.region].append(s.sources)
    for region, v in sorted(by.items(), key=lambda kv: statistics.median(kv[1])):
        print(f"{region}\t{len(v)}\t{ends.spread(v)}")
    work = [(s.sources, (next(j.seconds for j in first(x.run).jobs if j.name == n) - s.tools - s.sources) / s.files) for x in good if not cut(first(x.run)) for n, s in x.shards.items()]
    print(f"\n{len(work)} study jobs: correlation of the seconds for the sources with the seconds for each file after them: {statistics.correlation([a for a, _ in work], [b for _, b in work]):.2f}")
    return 0


def typical(seen: Iterable[Seen]) -> float:
    return statistics.median(s.sources for x in seen for s in x.shards.values())


def alike(old: Sequence[Seen], new: Sequence[Seen], within: int = NEAR) -> tuple[list[Seen], list[Seen]]:
    """The runs that have one of the other kind within so many files."""
    return ([x for x in old if any(abs(x.size - y.size) <= within for y in new)], [y for y in new if any(abs(x.size - y.size) <= within for x in old)])


def few(xs: Sequence[Time]) -> str:
    return f"{show_time(quantile(xs, 0.5))} ({len(xs)} runs)" if xs else "no run"


def compare() -> int:
    _, seen = records()
    good = usable(seen)
    sources = typical(good)
    five, six = [[x for x in good if x.run.studies == k] for k in (5, 6)]
    measures: tuple[tuple[str, Callable[[Seen], Time]], ...] = (
        ("longest study job", lambda x: longest(first(x.run))),
        (f"the same on even machines ({sources:.0f} s for the sources)", lambda x: even(first(x.run), x.shards, sources)),
        ("longest wait of an Agda job for a machine", lambda x: waited(first(x.run))),
        ("waiting on the deciding path", lambda x: held(first(x.run))),
        ("whole run, to its verdict", lambda x: ended(first(x.run))),
        ("machine time of the Agda jobs", lambda x: machine(first(x.run))))
    for title, (old, new) in ((f"## Like size: runs that have one of the other kind within {NEAR} files", alike(five, six)), ("## All runs, of any size", (five, six))):
        print(f"{title}\n{len(old)} runs with five jobs, {ends.spread(x.size for x in old)} files; {len(new)} with six, {ends.spread(x.size for x in new)} files")
        print("seconds\tquantile\tfive\tfive, limits\tsix\tsix, limits\tsix minus five\tits limits")
        for name, what in measures:
            for q in (0.5, 0.9):
                a, b = [[what(x) for x in xs] for xs in (old, new)]
                cells = [show_time(t) for ts in (a, b) for t in (quantile(ts, q), limits(ts, q))]
                print("\t".join([name, "median" if q == 0.5 else "nine tenths", *cells, *(show_time(d, "+") for d in difference(a, b, q))]))
        print()
    old, new = alike(five, six)
    sorts: Sequence[tuple[str, str, Callable[[Seen], str]]] = (
        ("by the number of study directories that differ from the base", "none, one, two or more", lambda x: ("none", "one", "two or more")[min(2, len(x.changed))]),
        ("by the sort of run", "main, landing, change", lambda x: x.run.source))
    for title, labels, sort in sorts:
        print(f"## Like size, {title}: median of the longest study job, five and six")
        for label in labels.split(", "):
            print("\t".join([label, *(few([longest(first(x.run)) for x in xs if sort(x) == label]) for xs in (old, new))]))
        print()
    five, six = [[x for x in xs if not cut(first(x.run))] for xs in (five, six)]     # a line needs times with an end
    print("## How much of the scatter is the machines': the longest study job by the line through the runs of its number of jobs")
    for k, xs in ((5, five), (6, six)):
        for name, what in measures[:2]:
            fit = ends.line([(x.size, what(x).low) for x in xs])
            off = sorted(what(x).low / fit(x.size) for x in xs)
            print(f"{k} jobs, {name}: {off[0]:.2f} to {off[-1]:.2f}, eight tenths within {off[len(off) // 10]:.2f} to {off[-1 - len(off) // 10]:.2f}; {fit.each:+.2f} s for each file more, {fit(2400):,.0f} s at 2,400 files")
    each = ends.line([(x.size, longest(first(x.run)).low) for x in five]).each * 5 / 6
    fit = ends.line([(x.size, longest(first(x.run)).low) for x in six])
    worst = max(longest(first(x.run)).low / fit(x.size) for x in six)
    print(f"if each file more adds 5/6 of what it added to five jobs ({each:.2f} s), a run as unlucky as the worst with six ({worst:.2f} times the line) reaches the limit at {2400 + (LIMIT / worst - fit(2400)) / each:,.0f} files")
    print("\n## On the deciding path, the last Agda job before a verdict")
    for k, xs in ((5, five), (6, six)):
        last = Counter(PART.sub("", [leg.name for leg in ends.path(first(x.run)) if leg.name.startswith("agda") and leg.name != "agda-verdict"][-1]) for x in xs)
        print(f"{k} jobs: " + ", ".join(f"{n} {w}" for w, n in last.most_common()))
    print("\n## Runs needed")
    for n in range(5, 200):
        if math.isfinite(limits([known(i) for i in range(n)], 0.9).high):
            print(f"an upper limit for the slowest tenth needs {n} runs")
            break
    return 0


def groups() -> int:
    _, seen = records()
    good = usable(seen)
    landings = [account(x, good) for x in good if x.run.source == "landing" and len(x.members) > 1]
    print("landing\tstudies\tchanges\twith a run of their own\tmachine s, once\tif charged to each change\tthe changes' own runs\tstudies of two changes\tstudies astray")
    by = {x.run.run: x for x in good}
    for a in landings:
        print(f"{a.landing}\t{len(by[a.landing].changed)}\t{a.members}\t{a.found}\t{a.once}\t{a.each}\t{a.own}\t{' '.join(a.twice) or '-'}\t{' '.join(a.astray) or '-'}")
    full = [a for a in landings if a.found == a.members]
    print(f"\n{len(landings)} landings of {sum(a.members for a in landings)} changes: {sum(a.once for a in landings):,} s of machine time, and {sum(a.each for a in landings):,} if each change is charged with the whole run")
    own = {x.run.head: runner_seconds(x.run) for x in good if x.run.source == "change"}
    mine = [own[m] for a in landings for m in by[a.landing].members if m in own]
    print(f"a landing's run, median: {statistics.median(a.once for a in landings):,.0f} s; a change's own run: {statistics.median(mine):,.0f} s ({len(mine)} recorded)")
    print(f"{len(full)} of them have a recorded run for each change: {sum(a.once for a in full):,} s for the landings and {sum(a.own for a in full):,} for the changes' own runs, which is other work and counts too")
    return 0


# --- Small made-up runs -------------------------------------------------------------------------------------------------------------

def rules() -> int:
    def run(name: str, *studies: tuple[int, str], source: str = "change", head: str = "", attempt: int = 1) -> Run:
        made = [Job(f"agda (studies{i + 1})", attempt, 10, 20, 20 + s, r) for i, (s, r) in enumerate(studies)]
        last = max(j.ended or 0 for j in made)
        return Run(name, "CI", source, 0, True, (Job("changes", attempt, 0, 5, 10, "success"), *made, Job(ends.VERDICT, attempt, last, last + 5, last + 9, "success")), head)

    def shard(files: int, *of: str, tools: int = 30, sources: int = 200) -> Shard:
        return Shard(files, of, tools, sources, "here")

    def seen(r: Run, *changed: str, members: tuple[str, ...] = (), files: int = 9) -> Seen:
        return Seen(r, files, {j.name: shard(files, j.name) for j in r.jobs if j.study}, changed, members)
    ok = "success"
    fine, killed = run("1", (900, ok), (1000, ok)), run("2", (900, ok), (1801, "cancelled"))
    broken, called_off = run("3", (900, ok), (40, "failure")), run("4", (900, ok), (400, "cancelled"))
    def once_more(r: Run, *seconds: int) -> Run:
        """The last study job starts again, and GitHub copies the others."""
        return replace(r, jobs=(*r.jobs, *(replace(j, attempt=2, created=5000) for j in r.jobs if j.name != "agda (studies2)"), *(Job("agda (studies2)", 2 + i, 5000, 5010, 5010 + s, ok) for i, s in enumerate(seconds))))
    again, saved = once_more(fine, 700), once_more(killed, 700, 600)
    many = [known(i * i / 7) for i in range(300)]
    tens = [known(10 * i) for i in range(1, 11)]
    some = [known(5), known(7), at_least(LIMIT), at_least(LIMIT)]
    a, b = seen(run("5", (100, ok), head="x"), "CA1A"), seen(run("6", (200, ok), head="y"), "CA1B")
    both = seen(run("7", (150, ok), source="landing"), "CA1A", "CA1B", members=("x", "y"))
    slow = run("8", (630, ok), (1230, ok))
    here = {"agda (studies1)": shard(1, "A", sources=200), "agda (studies2)": shard(1, "B", sources=400)}
    return ends.report([
        ("the longest job", longest(fine) == known(1000)),
        ("a job stopped at the limit: at least so long", longest(killed) == at_least(1801)),
        ("a job stopped at the limit: the run stays in the sample", [x.run.run for x in usable(map(seen, (fine, killed, broken, called_off)))] == ["1", "2"]),
        ("a job stopped at the limit: the whole run and its machine time are at least so long", (ended(killed), machine(killed)) == (at_least(1830), at_least(900 + 1801))),
        ("a job stopped at the limit: no deciding path", (held(killed), held(fine)) == (at_least(0), known(20))),
        ("a job stopped at the limit: the wait is known", waited(killed) == known(10)),
        ("a job stopped at the limit: its machine time counts", runner_seconds(killed) == runner_seconds(fine) + 801),
        ("a job that failed at once isn't a short one", ends.refuses(lambda: longest(broken))),
        ("a job that somebody cancelled wasn't stopped at the limit", not cut(called_off) and ends.refuses(lambda: longest(called_off))),
        ("a run without study jobs", ends.refuses(lambda: longest(replace(fine, jobs=fine.jobs[:1])))),
        ("a retry: the first attempt counts", longest(first(again)) == known(1000) and usable([seen(again)]) == [seen(again)]),
        ("a retry after the limit: the run stays slow", longest(first(saved)) == at_least(1801) and usable([seen(saved)]) == [seen(saved)]),
        ("a retry: copied jobs cost nothing", runner_seconds(again) == runner_seconds(fine) + 700),
        ("a retry: each study job's files count once, from the first success", {n: (j.attempt, j.seconds) for n, j in kept(saved.jobs).items()} == {"agda (studies1)": (1, 900), "agda (studies2)": (2, 700)}),
        ("even machines: the slower machine's job shrinks", even(slow, here, 200) == known(630)),
        ("even machines: the tools' time stays", even(slow, {**here, "agda (studies2)": shard(1, "B", sources=1200)}, 100) == known(330)),
        ("even machines: a stopped job leaves no upper end", even(killed, here, 200) == at_least(900)),
        ("two jobs of a run with the same group", parted([shard(1, "A", "B"), shard(1, "B", "C")]) == ["B"] and parted(here.values()) == []),
        ("the median and nine tenths", (quantile(tens, 0.5), quantile(tens, 0.9), quantile(tens, 1)) == (known(50), known(90), known(100))),
        ("stopped jobs move the median, but have no end", (quantile(some, 0.5), quantile(some, 0.75)) == (known(7), at_least(LIMIT))),
        ("no sample", ends.refuses(lambda: quantile([], 0.5))),
        ("limits for the median: the second and the ninth of ten", limits(tens, 0.5) == Time(20, 90)),
        ("limits for the median: two of ten without an end leave none above", limits([*tens[:8], at_least(90), at_least(100)], 0.5) == at_least(20)),
        ("limits for the tail: ten runs give no upper one", limits(tens, 0.9) == at_least(70)),
        ("limits: five runs give none for the median", limits(tens[:5], 0.5) == Time(-math.inf, math.inf)),
        ("limits: chances add up", abs(at_most(10, 10, 0.3) - 1) < 1e-12 and abs(at_most(0, 3, 0.5) - 0.125) < 1e-12),
        ("the difference of two samples, and nothing drawn if all are equal", difference([known(5)] * 4, [known(3)] * 4, 0.5) == (known(-2), known(-2))),
        ("the difference: no end above if the new one has none, none below if the old one has none", (difference([known(5)], [at_least(9)], 0.5)[0], difference([at_least(9)], [known(5)], 0.5)[0]) == (at_least(4), Time(-math.inf, -4))),
        ("the difference: the same each time", difference(many, many[::2], 0.5) == difference(many, many[::2], 0.5)),
        ("like size: only what has a neighbour", [[x.size for x in xs] for xs in alike([seen(fine, files=10), seen(fine, files=100)], [seen(fine, files=40), seen(fine, files=125)], 25)] == [[100], [125]]),
        ("a landing: its run counts once, the changes' own runs beside it", account(both, [a, b, both]) == Account("7", 2, 2, runner_seconds(both.run), 2 * runner_seconds(both.run), runner_seconds(a.run) + runner_seconds(b.run), (), ())),
        ("a landing: a change without a run of its own", (account(both, [a, both]).found, account(both, [a, both]).astray) == (1, ())),
        ("a landing: two changes of one study", account(both, [a, replace(b, changed=("CA1A", "CA1B")), both]).twice == ("CA1A",)),
        ("a landing: a study of no change", account(replace(both, changed=("CA1A", "CA1B", "CA1C")), [a, b, both]).astray == ("CA1C",)),
        ("a landing: a landing isn't a change of its own", account(both, [replace(a, run=replace(a.run, source="landing")), b, both]).found == 1),
    ])


# --- What collect.sh fetched ----------------------------------------------------------------------------------------------------------

def git(*args: str) -> str:
    r = subprocess.run(["git", "-C", str(HERE.parents[1]), *args], capture_output=True, text=True)
    need(r.returncode == 0, f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


def study_of(path: str) -> str | None:
    """The directory of a file that study jobs check, or None."""
    m = re.match(r"agda/(?:clients|test/refused)/([^/]+)/", path)
    return m[1] if m and m[1] != "main" and SOURCE.search(path) else None


def field(lines: Sequence[str], pattern: str, what: str) -> re.Match[str]:
    m = next((m for x in lines if (m := re.search(pattern, x))), None)
    need(m is not None, f"no {what} in the log")
    assert m is not None
    return m


def kept(jobs: Iterable[Job]) -> dict[str, Job]:
    """Of each study job the first attempt that succeeded: a job that ran twice checked the same files."""
    return {j.name: j for j in sorted(jobs, key=lambda j: -j.attempt) if j.study and j.result == "success" and not j.copied}


def read(place: Path) -> int:
    runs, jobs, shards, trees = list[str](), list[str](), list[str](), 0
    listed = {x["id"]: x for x in map(json.loads, (place / "runs.jsonl").read_text(encoding="utf-8").splitlines()) if x["name"] == "CI"}
    for run, r in sorted(listed.items()):
        head, branch = text(r["head_sha"]), text(r["head_branch"])
        source = "main" if branch == "main" else "landing" if branch.startswith("claude/batch-") else "change"
        raw = [j for j in map(json.loads, (place / "jobs" / f"{run}.jsonl").read_text(encoding="utf-8").splitlines()) if j["conclusion"] != "skipped"] if r["status"] == "completed" else []
        need(len({j["id"] for j in raw}) == len(raw), f"{run}: a job twice")
        ids = dict[Job, int]()
        for j in raw:
            created, started, ended_ = (second(text(j[k])) if j[k] else None for k in ("created_at", "started_at", "completed_at"))
            need(created is not None, f"{run}: a job without a time")
            ids[Job(text(j["name"]), int(j["run_attempt"]), created or 0, started, ended_, j["conclusion"] or "")] = j["id"]
        mine = sorted(ids, key=lambda j: (j.attempt, j.name))
        if any(j.study for j in mine) or any(j.attempt > 1 for j in mine):
            jobs += ["\t".join("" if v is None else str(v) for v in (run, j.attempt, j.name, j.created, j.started, j.ended, j.result)) for j in mine]
        logs = {j: (place / "logs" / f"{ids[j]}.txt").read_text(encoding="utf-8").replace("\ufeff", "").splitlines() for j in mine if j.study and not j.copied and (j.result == "success" or stopped(j))}
        done, checked = kept(mine), 0
        for name, j in sorted(done.items()):
            lines = logs[j]
            agda, group = second(field(lines, r"^(\S+) .*Checking ", "first check")[1]), second(field(lines, r"^(\S+) .*Checking .*/group-", "first group")[1])
            last = field(lines, r": \d+ sources; groups (.*): (\d+) files", "last word")
            checked += int(last[2])
            shards.append(f"{run}\t{name}\t{last[2]}\t{agda - (j.started or 0)}\t{group - agda}\t{field(lines, r' Region: (.+)$', 'region')[1]}\t{last[1]}")
        size, changed, members = "", list[str](), list[str]()
        if logs:
            merged = {(m[1], m[2]) for lines in logs.values() for x in lines if (m := re.search(r"HEAD is now at \w+ Merge (\w{40}) into (\w{40})", x))}
            need(source == "main" and not merged or len(merged) == 1 and {h for h, _ in merged} == {head}, f"{run}: what did it test?")
            base = next((b for _, b in merged), "") or git("rev-parse", f"{head}^1").strip()
            changed = sorted({g for p in git("diff", "--no-renames", "--name-only", f"{base}...{head}", "--", "agda/clients", "agda/test/refused").splitlines() if (g := study_of(p))})
            if source == "landing":
                members = [p[1] for x in git("log", "--first-parent", "--merges", "--reverse", "--format=%P", f"{base}..{head}").splitlines() if len(p := x.split()) == 2]
            tested = git("merge-tree", "--write-tree", base, head).strip()
            count = sum(study_of(p) is not None for p in git("ls-tree", "-r", "--name-only", tested, "agda/clients", "agda/test/refused").splitlines())
            size = str(count)
            if len(done) == len({j.name for j in mine if j.study}):
                need(count == checked, f"{run}: the study jobs checked {checked} files of {count}")
                trees += 1
        runs.append(f"{run}\t{source}\t{second(text(r['created_at']))}\t{r['status']}\t{head}\t{size}\t{' '.join(changed)}\t{' '.join(members)}")
    RECORDED.mkdir(exist_ok=True)
    for name, top, body in (("runs", "run\tsource\tcreated\tstatus\thead\tfiles\tchanged\tmembers", runs), ("jobs", "run\tattempt\tjob\tcreated\tstarted\tended\tresult", jobs),
                            ("shards", "run\tjob\tfiles\ttools\tsources\tregion\tgroups", shards)):
        (RECORDED / f"{name}.tsv").write_text("\n".join([top, *body]) + "\n", encoding="utf-8")
    print(f"{len(runs)} runs, {len(jobs)} jobs, {len(shards)} logs; in {trees} runs the study jobs' files add up to those of the tested tree, by git")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "compare": compare, "groups": groups}
    for c in commands:
        sub.add_parser(c)
    sub.add_parser("read").add_argument("dir", type=Path)
    args = ap.parse_args()
    try:
        return read(args.dir) if args.command == "read" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
