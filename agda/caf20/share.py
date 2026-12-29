#!/usr/bin/env python3
"""Eight study jobs since PR 1350, and why the longest got no shorter (step CAF20; doc/reports/REPORT-CAF20.md).

    share.py rules          the analysis on small made-up cases with known answers
    share.py runs           what was collected, and the job of 1,700 s apart
    share.py times          waits, downloads, longest job, verdict and machine time: with seven jobs, and with eight
    share.py why            the work that each job gets, and what growth and dealing did to the longest one
    share.py deals          other numbers of jobs, replayed on larger studies, and the room that each leaves
    share.py sturdy         other ways to deal, also those that need no maintained file, and with rounds of other sizes
    share.py group          one landing of several changes: wall time, active time and machine time
    share.py read DIR LOGS  makes recorded/*.tsv from what caf17/collect.sh put into DIR and lines.sh into LOGS

It uses the landed functions of CAF14 and CAF16 to CAF19 and reads their records with its own. Nothing here asks GitHub, runs Agda
or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import math
import re
import statistics
import sys
import zlib
from bisect import bisect_left
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from typing import Final
from unittest.mock import patch

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / step) for step in ("caf14", "caf16", "caf17", "caf18", "caf19")]
import ends  # noqa: E402
import margin  # noqa: E402
import shards  # noqa: E402
import split  # noqa: E402
import tail  # noqa: E402
from ends import NoVerdict, Run, clock, need, second  # noqa: E402
from shards import LIMIT, Seen, Shard, Time, first, known, longest, quantile, show_time  # noqa: E402
from split import Dealing, Group, Heard, Reading  # noqa: E402

RECORDED: Final = HERE / "recorded"
FOLDERS: Final = (*margin.FOLDERS, RECORDED)
STUDIES: Final = 8
EVEN: Final = 200           # seconds for the sources, on the machine that all times are brought to
NEARLY: Final = 1600
CLOSE: Final = "52337577446"    # the run with a study job of 1,700 s
THEN: Final = "be9e3a710e05983cd126d2d6187236abf04083e6"    # CAF19's base
BASE: Final = "5a3df3da925f27308e7ec899c02aec2e32423e3e"
NEWEST: Final = "CA32"      # the last round's directories
LETTERS: Final = "ABCDEFGHIJKLMNOPQRST"
NEXT: Final = tuple(Group(f"CA{n}{c}") for n in range(33, 40) for c in LETTERS)

Seconds = Mapping[Group, float]


# --- One study job ------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Work:
    """A study job of a recorded run: its machine, and when its log spoke of each directory, in seconds after the first one began."""
    run: str
    job: str
    shard: Shard
    seconds: int                # the whole job
    finish: float               # of the directories
    heard: tuple[Heard, ...]    # in the order in which the job took them

    @property
    def rest(self) -> float:
        """What is left beside the toolchain, the sources and the directories: the job's own beginning and end."""
        return self.seconds - self.shard.tools - self.shard.sources - self.finish

    def even(self, seconds: float) -> float:
        """As long as this would take on the even machine."""
        return seconds * EVEN / self.shard.sources

    def spent(self, reading: Reading = split.MIDDLE) -> list[tuple[Group, float]]:
        """The even seconds of each directory. A log doesn't say when one ends: CAF14's readings."""
        return [(r.group, self.even(r.end - r.begin)) for r in split.ends(self.heard, self.finish, reading)]


def lasts(clocked: float, tools: float, sources: float, rest: float) -> float:
    """A job whose directories take so many even seconds, on a machine that needs `sources` for the sources."""
    return tools + sources + clocked * sources / EVEN + rest


def times_of(works: Iterable[Work], reading: Reading = split.MIDDLE) -> Seconds:
    return split.medians(x for w in works for x in w.spent(reading))


# --- Dealing ------------------------------------------------------------------------------------------------------------------------

def lightest(cost: Mapping[Group, float], jobs: int) -> Dealing:
    """The costliest directory first, each to the job that has the least so far."""
    need(jobs > 0, "no job to deal to")
    load, dealing = [0.0] * jobs, dict[Group, split.Job]()
    for g in sorted(cost, key=lambda g: (-cost[g], g.encode())):
        j = load.index(min(load))
        dealing[g], load[j] = split.Job(j), load[j] + cost[g]
    return dealing


def shifted(groups: Iterable[Group], jobs: int) -> Dealing:
    """In turn, but each pass over the jobs begins one job later."""
    return {g: split.Job((i + i // jobs) % jobs) for i, g in enumerate(sorted(groups, key=lambda g: g.encode()))}


def there_and_back(groups: Iterable[Group], jobs: int) -> Dealing:
    """In turn, every second pass from the last job to the first."""
    return {g: split.Job(i % jobs if i // jobs % 2 == 0 else jobs - 1 - i % jobs) for i, g in enumerate(sorted(groups, key=lambda g: g.encode()))}


def hashed(groups: Iterable[Group], jobs: int, salt: str = "") -> Dealing:
    """By the name alone: another directory never moves this one."""
    return {g: split.Job(zlib.crc32((salt + g).encode()) % jobs) for g in groups}


def reached(imports: Mapping[str, Sequence[str]], files: Iterable[str]) -> set[str]:
    """The files and all that they import, however far away."""
    found, left = set[str](), list(files)
    while left:
        if (f := left.pop()) not in found:
            found.add(f)
            left += imports[f]
    return found


def by_letter(groups: Iterable[Group]) -> dict[str, tuple[Group, ...]]:
    """The directories of the rounds that have one for each letter from A to T, by that letter."""
    rounds = defaultdict[str, dict[str, Group]](dict)
    for g in groups:
        if m := re.fullmatch(r"(CA\d+)([A-Z])", g):
            rounds[m[1]][m[2]] = g
    return {c: tuple(r[c] for _, r in sorted(rounds.items()) if set(r) == set(LETTERS)) for c in LETTERS}


def clocks(dealing: Dealing, seconds: Seconds, jobs: int) -> tuple[float, ...]:
    """How long the directories of each job take, four at a time, in the order in which the script takes them."""
    order = split.order_of(frozenset(dealing))
    need(sorted(order) == sorted(dealing), "the order lists other directories than the dealing")
    return tuple(max((r.end for r in split.schedule([g for g in order if dealing[g] == j], seconds)), default=0.0) for j in range(jobs))


@dataclass(frozen=True)
class Luck:
    """What a job may meet, each drawn for itself: a machine, by its seconds for the sources, and the model's error."""
    machines: tuple[float, ...]
    errors: tuple[float, ...]       # recorded over predicted, ascending
    tools: float
    rest: float

    def within(self, clocked: float, seconds: float) -> float:
        """The chance that a job with such directories takes less than `seconds`."""
        return statistics.fmean(bisect_left(self.errors, seconds / lasts(clocked, self.tools, m, self.rest)) / len(self.errors) for m in self.machines)

    def in_time(self, mine: Iterable[float], seconds: float) -> float:
        return math.prod(self.within(c, seconds) for c in mine)

    def longest(self, mine: Sequence[float], q: float) -> int:
        """In whole seconds: the longest job of so large a share of the runs is shorter."""
        low, high = 0, 1
        while self.in_time(mine, high) < q:
            low, high = high, 2 * high
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (low, middle) if self.in_time(mine, middle) >= q else (middle, high)
        return high


# --- The records ----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Directory:
    then: int       # files at CAF19's base
    now: int        # and at this step's
    size: int       # bytes now
    reach: int      # bytes of its files and of all the study's modules that they import


def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def with_jobs(seen: Iterable[Seen], studies: int) -> list[Seen]:
    return margin.with_jobs(seen, studies)


def works(seen: Iterable[Seen]) -> list[Work]:
    """The study jobs whose directories are recorded."""
    heard = defaultdict[tuple[str, str], list[Heard]](list)
    for r in rows("groups.tsv"):
        heard[r["run"], r["job"]].append(Heard(Group(r["group"]), float(r["first"]), float(r["last"])))
    finish = {(r["run"], r["job"]): float(r["finish"]) for r in rows("work.tsv")}
    need(set(heard) == set(finish), "a job without directories, or directories without a job")
    found = [Work(x.run.run, j.name, x.shards[j.name], j.seconds, finish[x.run.run, j.name], tuple(heard[x.run.run, j.name]))
             for x in seen for j in first(x.run).jobs if (x.run.run, j.name) in finish]
    need(len(found) == len(finish), "directories of a job that isn't in the sample")
    for w in found:
        need({h.group for h in w.heard} == set(w.shard.groups), f"{w.run} {w.job}: other directories than its last word says")
    return found


def directories() -> dict[Group, Directory]:
    return {Group(r["group"]): Directory(int(r["then"]), int(r["now"]), int(r["bytes"]), int(r["reach"])) for r in rows("directories.tsv")}


def split_seven(seen: Sequence[Seen]) -> tuple[list[Seen], list[Seen]]:
    """The runs with seven jobs: CAF19's, and those after its records."""
    old = {x.run.run for x in margin.records()[1]}
    seven = with_jobs(seen, 7)
    return [x for x in seven if x.run.run in old], [x for x in seven if x.run.run not in old]


# --- What is shown -----------------------------------------------------------------------------------------------------------------------

def show_runs() -> int:
    runs, seen = margin.records(FOLDERS)
    old, late = split_seven(seen)
    eight = [x for x in seen if x.run.studies == STUDIES]
    print("runs\tnumber\tbegan, UTC\tfiles\tby sort\tstarted again\tstudy jobs not successful\tlongest study job")
    for name, mine in (("seven jobs, CAF19's", old), ("seven jobs, later", late), ("eight jobs", eight)):
        jobs = [j for x in mine for j in x.run.jobs if j.study and not j.copied]
        print(f"{name}\t{len(mine)}\t{clock(mine[0].run.created)} to {clock(mine[-1].run.created)}\t{min(x.size for x in mine):,} to {max(x.size for x in mine):,}\t"
              + ", ".join(f"{n} {w}" for w, n in sorted(Counter(x.run.source for x in mine).items())) + f"\t{sum(x.run.attempts > 1 for x in mine)}\t{sum(j.result != 'success' for j in jobs)} of {len(jobs)}\t{max(j.seconds for j in jobs):,}")
    need(len(with_jobs(eight, STUDIES)) == len(eight), "a run with eight jobs isn't usable")
    left = [x for x in seen if x not in shards.usable(seen) and x.run.created >= late[0].run.created]
    print(f"\nleft out since then: {', '.join(f'{x.run.run} ({ends.unfit(first(x.run))})' for x in left) or 'none'}; CI runs in the window without study jobs: {sum(not r.studies and r.created >= late[0].run.created for r in runs)}")
    print(f"with none of {len(eight)} stopped at the limit, fewer than {tail.none_of(len(eight)):.1%} of such runs are, with {shards.SURE:.0%} certainty")
    n, at = tail.widest([x.size for x in eight], 2 * shards.NEAR)
    print(f"of like size, within {shards.NEAR} files of a middle: {n} at the most ({at:,} to {at + 2 * shards.NEAR:,} files), of the {tail.ENOUGH} needed for a tail")

    print(f"\n## Study jobs of {NEARLY:,} s and more, of all {sum(len(y.shards) for y in shards.usable(seen)):,} recorded\nrun\tbegan, UTC\tstudy jobs\tjob\tseconds\tfiles\tseconds for the sources")
    for y in shards.usable(seen):
        for j in first(y.run).jobs:
            if j.study and j.seconds >= NEARLY:
                print(f"{y.run.run}\t{clock(y.run.created)}\t{y.run.studies}\t{j.name}\t{j.seconds:,}\t{y.shards[j.name].files}\t{y.shards[j.name].sources}")

    x = next(x for x in late if x.run.run == CLOSE)
    every = sorted(s.sources for y in shards.usable(seen) for s in y.shards.values())
    print(f"\n## The run {CLOSE}, seven jobs, {x.size:,} files\njob\tseconds\tfiles\tseconds for the sources\tseconds on a machine with {EVEN}")
    for j in sorted((j for j in first(x.run).jobs if j.study), key=lambda j: j.name):
        s = x.shards[j.name]
        print(f"{j.name}\t{j.seconds:,}\t{s.files}\t{s.sources}\t{s.tools + (j.seconds - s.tools) * EVEN / s.sources:,.0f}")
    print(f"seconds for the sources in all {len(every):,} recorded study jobs: median {statistics.median(every):.0f}, the four most {', '.join(map(str, every[-4:]))}")
    return 0


def downloads(x: Seen) -> Time:
    """The most that a study job of the run needed for the checkout and the toolchain, which it downloads."""
    return known(max(s.tools for s in x.shards.values()))


def machines(x: Seen) -> Time:
    return known(statistics.median(s.sources for s in x.shards.values()))


MEASURES: Final[tuple[tuple[str, Callable[[Seen], Time]], ...]] = (
    ("longest study job", lambda x: longest(first(x.run))),
    (f"the same on machines with {EVEN} s for the sources", lambda x: shards.even(first(x.run), x.shards, EVEN)),
    ("seconds for the sources, the run's median machine", machines),
    ("longest wait of an Agda job for a machine", lambda x: shards.waited(first(x.run))),
    ("waiting on the deciding path", lambda x: shards.held(first(x.run))),
    ("longest download of the toolchain", downloads),
    ("whole run, to its verdict", lambda x: shards.ended(first(x.run))),
    ("machine time of the Agda jobs", lambda x: shards.machine(first(x.run))),
    ("machine time of all jobs", lambda x: known(ends.runner_seconds(x.run))))


def show_times() -> int:
    _, seen = margin.records(FOLDERS)
    old, late = split_seven(seen)
    eight = with_jobs(seen, STUDIES)
    seven = [x for x in late if x.run.run != CLOSE]
    print(f"seconds; seven jobs: {len(old)} runs of CAF19, and {len(seven)} later ones without {CLOSE}; eight jobs: {len(eight)} runs")
    print("\tquantile\tseven, CAF19's\tits limits\tseven, later\tits limits\teight\tits limits\teight minus CAF19's\tits limits\teight minus the later\tits limits\teight, most")
    for name, what in MEASURES:
        a, b, c = ([what(x) for x in xs] for xs in (old, seven, eight))
        for q in (0.5, 0.9):
            print("\t".join([name, "median" if q == 0.5 else "nine tenths", *(show_time(t) for ts in (a, b, c) for t in (quantile(ts, q), shards.limits(ts, q))),
                             *(show_time(d, "+") for ts in (a, b) for d in shards.difference(ts, c, q)), show_time(quantile(c, 1))]))
    last = Counter(tail.critical(first(x.run)).name for x in eight)
    print("\nthe deciding Agda job with eight: " + ", ".join(f"{n} {w}" for w, n in last.most_common()))
    near = shards.alike([*old, *late], eight)
    print(f"of like size, within {shards.NEAR} files: {len(near[0])} runs with seven, {len(near[1])} with eight; too few to compare")
    return 0


def judged(mine: Sequence[Work], seconds: Seconds) -> list[float]:
    """Of each job: what it took over what the model says for its machine."""
    rest = statistics.median(w.rest for w in mine)
    return [w.seconds / lasts(max(r.end for r in split.schedule([h.group for h in w.heard], seconds)), w.shard.tools, w.shard.sources, rest) for w in mine]


def from_others(mine: Sequence[Work]) -> list[float]:
    """`judged`, each run by the times that the other runs give."""
    return [e for run in sorted({w.run for w in mine}) for e in judged([w for w in mine if w.run == run], times_of(w for w in mine if w.run != run))
            ] if len({w.run for w in mine}) > 1 else []


def predicted(x: Seen, seconds: Seconds, rest: float) -> dict[str, float] | None:
    """The study jobs of a run whose directories aren't recorded one by one. None if one has no time yet."""
    if any(g not in seconds for s in x.shards.values() for g in s.groups):
        return None
    return {n: lasts(max(r.end for r in split.schedule([Group(g) for g in s.groups], seconds)), s.tools, s.sources, rest) for n, s in x.shards.items()}


def show_why() -> int:
    _, seen = margin.records(FOLDERS)
    old, late = split_seven(seen)
    eight = with_jobs(seen, STUDIES)
    mine = works(eight)
    seconds, rest = times_of(mine), statistics.median(w.rest for w in mine)
    print(f"## Each job on a machine with {EVEN} s for the sources: medians of its runs\njobs\tjob\tfiles\tdirectories' own seconds\tuntil all are done\truns in which it was the longest")
    for name, xs in (("seven, CAF19's", old), ("eight", eight)):
        table, top = defaultdict[str, list[tuple[float, ...]]](list), Counter[str]()
        by = {(w.run, w.job): w for w in mine}
        for x in xs:
            took = {j.name: (j.seconds - (s := x.shards[j.name]).tools - s.sources - rest) * EVEN / s.sources for j in first(x.run).jobs if j.study}
            top[max(took, key=lambda n: took[n])] += 1
            for n, t in took.items():
                w = by.get((x.run.run, n))
                table[n].append((x.shards[n].files, sum(t for _, t in w.spent()) if w else math.nan, t))
        for n, v in sorted(table.items()):
            files, own, t = (statistics.median(c) for c in zip(*v))
            print(f"{name}\t{n}\t{files:,.0f}\t{'' if math.isnan(own) else f'{own:,.0f}'}\t{t:,.0f}\t{top[n]}")

    print("\n## The model against the records: recorded over predicted seconds of a job")
    ratios = from_others(mine)
    print(f"eight jobs, each run by the other {len(eight) - 1}: {len(ratios)} jobs, {min(ratios):.2f} to {max(ratios):.2f}, median {statistics.median(ratios):.2f}")
    for name, xs in (("seven jobs, CAF19's", old), ("seven jobs, later", late)):
        pairs = [(x, p) for x in xs if (p := predicted(x, seconds, rest)) is not None]
        ratios = [j.seconds / p[j.name] for x, p in pairs for j in first(x.run).jobs if j.study]
        print(f"{name}, by the times from eight: {len(ratios)} jobs, {min(ratios):.2f} to {max(ratios):.2f}, median {statistics.median(ratios):.2f}; the longest job of a run is the one that the model says in "
              + f"{sum(max(p, key=lambda n: p[n]) == max((j for j in first(x.run).jobs if j.study), key=lambda j: j.seconds).name for x, p in pairs)} of {len(pairs)}")

    study = directories()
    then, now = [g for g, d in study.items() if d.then], [g for g, d in study.items() if d.now]
    need(set(now) <= set(seconds), f"no time for {sorted(set(now) - set(seconds))}")
    print(f"\n## What changed the longest job: seconds until all of its directories are done, on a machine with {EVEN}\n\tlongest\tmean of the jobs\tlongest over mean")
    for name, groups, k in ((f"CAF19's study, {len(then)} directories, seven jobs", then, 7), ("the same, eight jobs", then, 8), (f"the study now, {len(now)} directories, seven jobs", now, 7), ("the study now, eight jobs", now, 8)):
        c = clocks(split.deal(groups, k), seconds, k)
        print(f"{name}\t{max(c):,.0f}\t{statistics.fmean(c):,.0f}\t{max(c) / statistics.fmean(c):.2f}")
    print("by the extreme readings of the logs, the study now, seven and eight jobs: "
          + "; ".join(" and ".join(f"{max(clocks(split.deal(now, k), t, k)):,.0f}" for k in (7, 8)) for t in (times_of(mine, r) for r in split.EXTREMES)))
    dealing = split.deal(now, STUDIES)
    big = sorted(now, key=lambda g: -seconds[g])[:40]
    count = Counter(dealing[g] for g in big)
    print(f"the 40 costliest directories ({seconds[big[-1]]:.0f} to {seconds[big[0]]:.0f} s) by job, eight jobs: {' '.join(str(count[split.Job(j)]) for j in range(STUDIES))}")
    rounds = by_letter(now)
    print(f"\n## The {len(rounds['A'])} rounds with {len(rounds)} directories each, {min(rounds['A'])} to {max(rounds['T'])}: how many different jobs the directories of one letter get\njobs\tdifferent jobs for a letter\tjob: the letters that it gets")
    for k in (7, 8, 9, 10):
        d = split.deal(now, k)
        gets = [sorted({c for c, gs in rounds.items() if any(d[g] == j for g in gs)}) for j in range(k)]
        print(f"{k}\t{statistics.fmean(len({d[g] for g in gs}) for gs in rounds.values()):.0f}\t" + ("  ".join(f"{j + 1}: {' '.join(v)}" for j, v in enumerate(gets)) if max(map(len, gets)) < 10 else "each gets most letters"))
    print("mean seconds of a letter: " + ", ".join(f"{c} {statistics.fmean(seconds[g] for g in gs):.0f}" for c, gs in sorted(rounds.items(), key=lambda kv: -statistics.fmean(seconds[g] for g in kv[1]))))
    print(f"\na directory's seconds: correlation with its files {statistics.correlation([study[g].now for g in now], [seconds[g] for g in now]):.2f}, with its bytes {statistics.correlation([study[g].size for g in now], [seconds[g] for g in now]):.2f}, with its bytes and those of all that it imports {statistics.correlation([study[g].reach for g in now], [seconds[g] for g in now]):.2f}")
    return 0


Way = Callable[[Sequence[Group], int], Dealing]


def luck_of(seen: Sequence[Seen], mine: Sequence[Work]) -> Luck:
    return Luck(tuple(sorted(s.sources for x in shards.usable(seen) for s in x.shards.values())), tuple(sorted(from_others(mine))),
                statistics.median(w.shard.tools for w in mine), statistics.median(w.rest for w in mine))


@dataclass(frozen=True)
class Replay:
    """Today's directories and the next ones, and the ways to deal them."""
    now: tuple[Group, ...]
    seconds: Seconds
    files: Mapping[Group, float]
    ways: tuple[tuple[str, Way], ...]

    def grown(self, more: int) -> tuple[Group, ...]:
        return (*self.now, *NEXT[:more])


def replay(mine: Sequence[Work]) -> Replay:
    study, times = directories(), times_of(mine)
    now = tuple(g for g, d in study.items() if d.now)
    newest = [g for g in now if g.startswith(NEWEST)]

    def with_next(known_: Mapping[Group, float]) -> dict[Group, float]:
        """The next directories are like the mean of the last round's."""
        return {g: known_[g] for g in now} | dict.fromkeys(NEXT, statistics.fmean(known_[g] for g in newest))
    seconds, files, size, reach = (with_next(x) for x in (times, *({g: float(what(d)) for g, d in study.items()} for what in WEIGHTS)))
    middle = statistics.median(times.values())
    old = {g: middle if g in newest or g in NEXT else seconds[g] for g in (*now, *NEXT)}     # what a record made before the last round knows

    def by(cost: Mapping[Group, float]) -> Way:
        return lambda gs, k: lightest({g: cost[g] for g in gs}, k)
    return Replay(now, seconds, files, (
        ("in turn, as now", split.deal), ("in turn, each pass one job later", shifted), ("in turn, there and back", there_and_back), ("by a hash of the name", hashed),
        ("by files", by(files)), ("by bytes", by(size)), ("by bytes with all imports", by(reach)),
        ("by recorded times, the newest round unknown", by(old)), ("by the true times, which nobody has", by(seconds))))


WEIGHTS: Final[tuple[Callable[[Directory], int], ...]] = (lambda d: d.now, lambda d: d.size, lambda d: d.reach)


def cut_rounds(groups: Sequence[Group], size: int) -> list[Group]:
    """The study as if each round from A to T had had only so many directories."""
    dropped = {g for c, gs in by_letter(groups).items() if LETTERS.index(c) >= size for g in gs}
    return [g for g in groups if g not in dropped]


def show_sturdy() -> int:
    _, seen = margin.records(FOLDERS)
    mine = works(with_jobs(seen, STUDIES))
    r, luck = replay(mine), luck_of(seen, mine)
    for more in (0, 20):
        print(f"## {sum(r.files[g] for g in r.grown(more)):,.0f} files\njobs\tdealt\tlongest, even machine\tover the mean\tlongest job, half of the runs\tover nine in turn\tnine tenths\tover nine in turn\truns with a job at the limit")
        best = clocks(split.deal(r.grown(more), 9), r.seconds, 9)
        half, tenth = luck.longest(best, 0.5), luck.longest(best, 0.9)
        for k in (8, 9):
            for name, way in r.ways:
                c = clocks(way(r.grown(more), k), r.seconds, k)
                a, b = luck.longest(c, 0.5), luck.longest(c, 0.9)
                print(f"{k}\t{name}\t{max(c):,.0f}\t{max(c) / statistics.fmean(c):.2f}\t{a:,}\t{a / half - 1:+.1%}\t{b:,}\t{b / tenth - 1:+.1%}\t{1 - luck.in_time(c, LIMIT):.1%}")
        print()
    print("## Longest over mean, today's study as if its eight full rounds had had fewer directories, 10 to 20\njobs\tdealt\tleast\tmean\tmost\teach")
    hashes: tuple[tuple[str, Way], ...] = tuple((f"by a hash of the name, salt {s}", partial(hashed, salt=s)) for s in "abcde")
    for k in (8, 9):
        for name, way in (*r.ways, *hashes):
            over = [max(c) / statistics.fmean(c) for n in range(10, 21) if (c := clocks(way(cut_rounds(r.now, n), k), r.seconds, k))]
            print(f"{k}\t{name}\t{min(over):.2f}\t{statistics.fmean(over):.2f}\t{max(over):.2f}\t{' '.join(f'{x:.2f}' for x in over)}")
    return 0


def show_deals() -> int:
    _, seen = margin.records(FOLDERS)
    mine = works(with_jobs(seen, STUDIES))
    r, luck = replay(mine), luck_of(seen, mine)
    now, seconds, total = r.now, r.seconds, sum(r.files[g] for g in r.now)
    files = r.files[NEXT[0]]
    print(f"{len(now)} directories, {total:,.0f} files. More directories are named {NEXT[0]}, {NEXT[1]} and so on, each like the mean of the last round's: {seconds[NEXT[0]]:.0f} s, {files:.1f} files.")
    print(f"Machines: {len(luck.machines):,} recorded ones. The model's error: {len(luck.errors)} recorded jobs. Beside the directories: {luck.tools:.0f} s for the toolchain, the machine's time for the sources, and {luck.rest:.0f} s.\n")
    print("directories more\tfiles\tjobs\tlongest, even machine\tover the mean\tlongest job, half of the runs\tnine tenths\truns with a job at the limit")
    for more in (0, 20, 34, 57):
        groups = [*now, *NEXT[:more]]
        for k in (7, 8, 9, 10):
            c = clocks(split.deal(groups, k), seconds, k)
            print(f"{more}\t{total + more * files:,.0f}\t{k}\t{max(c):,.0f}\t{max(c) / statistics.fmean(c):.2f}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, LIMIT):.1%}")

    print("\n## In turn, while directories are added one by one: the longest over the mean\njobs\tleast\tmedian\tmost\tthe longest job changes its number")
    for k in (7, 8, 9, 10):
        found = [clocks(split.deal([*now, *NEXT[:n]], k), seconds, k) for n in range(58)]
        over = [max(c) / statistics.fmean(c) for c in found]
        at = [c.index(max(c)) for c in found]
        print(f"{k}\t{min(over):.2f}\t{statistics.median(over):.2f}\t{max(over):.2f}\t{sum(a != b for a, b in zip(at, at[1:]))} times")
    seen_, said = [longest(first(x.run)).low for x in with_jobs(seen, STUDIES)], clocks(split.deal(now, STUDIES), seconds, STUDIES)
    print(f"\nThe {len(seen_)} recorded runs with eight jobs: {statistics.median(seen_):,.0f} s at the median, {sum(t >= luck.longest(said, 0.9) for t in seen_)} at or above what the model gives for nine tenths.")
    return 0


# One landing whose idle time is known. The times are those of doc/trace/I44.md and of the merge's commit.
@dataclass(frozen=True)
class Landing:
    run: str
    commit: str
    idle: tuple[str, str]


GROUP: Final = Landing("52370849597", "8745cc7142f21e97469b0335ad22c2a49a6943ab", ("2026-12-28T20:04:56Z", "2026-12-28T20:17:45Z"))


def active(begin: int, end: int, idle: Iterable[tuple[int, int]]) -> int:
    """The seconds between the two that lie in no idle span. Spans may overlap."""
    need(begin <= end, "it ends before it begins")
    at, gone = begin, 0
    for a, b in sorted(idle):
        need(a <= b, "an idle span ends before it begins")
        a, b = max(a, at), min(b, end)
        if a < b:
            gone, at = gone + b - a, b
    return end - begin - gone


def show_group() -> int:
    runs, seen = margin.records(FOLDERS)
    x = next(x for x in seen if x.run.run == GROUP.run)
    listed = {r["pull"]: r["commits"].split() for r in rows("members.tsv") if r["landing"] == GROUP.run}
    landed = next(int(r["landed"]) for r in rows("landed.tsv") if r["run"] == GROUP.run)
    begin, tested = x.run.created, x.run.created + ends.whole(first(x.run))
    idle = (second(GROUP.idle[0]), second(GROUP.idle[1]))
    b = tail.bill(x, listed, runs)
    print(f"landing {GROUP.run}: {' '.join(f'#{p}' for p in listed)}, {x.size:,} files")
    print(f"its test began {clock(begin)}, had its verdict after {tested - begin:,} s, and it landed after {landed - begin:,} s")
    print(f"idle by I44: {idle[1] - idle[0]:,} s; active: {active(begin, landed, [idle]):,} s, of which {active(tested, landed, [idle]):,} after the verdict")
    once = sum(b.group.values())
    print(f"machine time: the landing's run {once:,} s, once; the changes' last runs {sum(b.last.values()):,} ({len(b.last)}); their earlier runs {sum(b.earlier.values()):,} ({len(b.earlier)}); together {b.total:,}")
    return 0


# --- Small made-up cases -----------------------------------------------------------------------------------------------------------------

def rules() -> int:
    def g(names: str) -> list[Group]:
        return [Group(n) for n in names.split()]

    def shard(sources: int, tools: int = 30) -> Shard:
        return Shard(2, ("A", "B"), tools, sources, "here")
    heard = (Heard(Group("A"), 0, 10), Heard(Group("B"), 1, 30))
    slow, fast = Work("1", "agda (studies1)", shard(400), 500, 40, heard), Work("2", "agda (studies1)", shard(200), 280, 20, (Heard(Group("A"), 0, 10), Heard(Group("B"), 1, 20)))
    cost = dict(zip(g("A B C D E"), (5.0, 4.0, 3.0, 3.0, 3.0)))
    sure = Luck((200, 400), (1.0,), 30, 10)
    shaky = Luck((200,), (0.9, 1.0, 1.5), 0, 0)
    six = dict(zip(g("A B C D E F"), (10.0, 20.0, 30.0, 40.0, 50.0, 60.0)))
    return ends.report([
        ("a job: what is beside its directories", (slow.rest, fast.rest) == (30, 30)),
        ("a job: the slow machine's seconds shrink", slow.even(40) == 20 and fast.even(40) == 40),
        ("a job: each directory by the middle reading, on the even machine", slow.spent() == [(Group("A"), 12.5), (Group("B"), 17.0)]),
        ("a job: the reading matters only for the end", slow.spent(Reading(True, 0.0)) == [(Group("A"), 5.0), (Group("B"), 14.5)]),
        ("a directory's time is the median of its runs", dict(times_of([slow, fast])) == {Group("A"): (12.5 + 15) / 2, Group("B"): (17 + 19) / 2}),
        ("a job lasts longer on a slow machine, but the toolchain doesn't", (lasts(100, 30, 200, 10), lasts(100, 30, 400, 10)) == (340, 640)),
        ("the model on what it is made from", judged([fast], {Group("A"): 15.0, Group("B"): 20.0}) == [1.0]),
        ("the lightest job gets the next directory", dict(lightest(cost, 2)) == {Group("A"): 0, Group("B"): 1, Group("C"): 1, Group("D"): 0, Group("E"): 1}),
        ("the lightest: every directory once, and none is lost with more jobs than directories", set(lightest(cost, 9)) == set(cost) and len(set(lightest(cost, 9).values())) == 5),
        ("the lightest: no jobs", ends.refuses(lambda: lightest(cost, 0))),
        ("the lightest: names decide between equals, whatever the order they come in", lightest(dict.fromkeys(g("B A"), 3.0), 2) == dict(zip(g("A B"), (0, 1)))),
        ("one job later after each pass", [shifted(cost, 2)[x] for x in cost] == [0, 1, 1, 0, 0]),
        ("there and back", [there_and_back(cost, 2)[x] for x in cost] == [0, 1, 1, 0, 0] and [there_and_back(six, 3)[x] for x in six] == [0, 1, 2, 2, 1, 0]),
        ("a hash: another directory moves none", all(hashed(six, 4)[x] == hashed(cost, 4)[x] for x in cost) and hashed(NEXT, 4, "a") != hashed(NEXT, 4)),
        ("every way deals every directory to a job that exists", all(set(d) == set(NEXT) and set(d.values()) <= set(range(9)) for d in (shifted(NEXT, 9), there_and_back(NEXT, 9), hashed(NEXT, 9)))),
        ("imports: far away, in a circle, and each once", reached({"a": ["b"], "b": ["c", "b"], "c": ["a"], "d": ["a"]}, ["a"]) == {"a", "b", "c"}),
        ("smaller rounds: the last letters go, other directories stay", cut_rounds([*NEXT[:20], Group("Z")], 2) == [NEXT[0], NEXT[1], Group("Z")]),
        ("letters: only rounds that have them all", by_letter([*map(Group, (f"CA7{c}" for c in LETTERS)), *g("CA8A CA8B"), Group("Alone")])["B"] == (Group("CA7B"),)),
        ("letters: ten jobs give one letter to one job, nine don't", [len({split.deal(NEXT, k)[x] for x in by_letter(NEXT)["Q"]}) for k in (8, 9, 10)] == [2, 7, 1]),
        ("clocks: four at a time", clocks(split.deal(six, 1), {k: 10.0 for k in six}, 1) == (20.0,)),
        ("clocks: each job by itself, an empty one at once", clocks({k: split.Job(0 if k in g("A B") else 1) for k in six}, six, 3) == (20.0, max(r.end for r in split.schedule([x for x in split.order_of(frozenset(six)) if x not in g("A B")], six)), 0.0)),
        ("luck: the chance is that of the machines", (sure.within(100, 341), sure.within(100, 340), sure.within(100, 641)) == (0.5, 0.0, 1.0)),
        ("luck: the chance is that of the errors too", abs(shaky.within(0, 201) - 2 / 3) < 1e-12),
        ("luck: all jobs must be in time", sure.in_time([100, 100], 341) == 0.25),
        ("luck: the longest of half of the runs, and of all", (sure.longest([100], 0.5), sure.longest([100], 1), sure.longest([100, 100], 0.5)) == (341, 641, 641)),
        ("active time: idle spans inside, across an end, twice, and outside", (active(0, 100, [(10, 20)]), active(0, 100, [(90, 150), (-5, 5)]), active(0, 100, [(10, 30), (20, 40), (10, 30)]), active(0, 100, [(200, 300)])) == (90, 85, 70, 100)),
        ("active time: a span that ends before it begins", ends.refuses(lambda: active(0, 100, [(20, 10)]))),
        ("a log: the directories in the order of its last word, and when all are done", hear(LINES, ["B", "A"]) == ((Heard(Group("B"), 2, 2), Heard(Group("A"), 0, 5)), 9)),
        ("a log: a directory that it never names", ends.refuses(lambda: hear(LINES, ["A", "B", "C"]))),
        ("a log: a directory that its last word leaves out", ends.refuses(lambda: hear(LINES, ["A"]))),
    ])


# --- What was fetched ----------------------------------------------------------------------------------------------------------------------

LINES: Final = """2026-12-28T10:00:00.1Z Checking A.X (/tmp/x/group-A/clients/A/X.agda).
2026-12-28T10:00:02.1Z  Checking B.X (/tmp/x/group-B/clients/B/X.agda).
2026-12-28T10:00:05.1Z Checking A.Y (/tmp/x/group-A/clients/A/Y.agda).
2026-12-28T10:00:09.9Z studies1: 9 sources; groups B A: 3 files of clients and refusals as expected
"""


def hear(log: str, groups: Sequence[str]) -> tuple[tuple[Heard, ...], int]:
    """When the log first and last names a module of each directory, and when all were done, after the first word."""
    said = defaultdict[str, list[int]](list)
    for stamp, group in re.findall(r"^\ufeff?(\S+)Z +Checking \S+ \(\S*?/group-([^/]+)/", log, re.M):
        said[group].append(second(stamp[:19] + "Z"))
    done = re.search(r"^\ufeff?(\S+)Z studies\d+: \d+ sources; groups ", log, re.M)
    need(done is not None, "no last word")
    assert done is not None
    need(set(said) == set(groups), f"other directories: {sorted(set(said) ^ set(groups))}")
    zero = min(map(min, said.values()))
    return tuple(Heard(Group(g), min(said[g]) - zero, max(said[g]) - zero) for g in groups), second(done[1][:19] + "Z") - zero


def listed_at(revision: str) -> dict[Group, tuple[int, int]]:
    """Files and bytes of each directory of the study."""
    found = defaultdict[Group, list[int]](list)
    for line in shards.git("ls-tree", "-r", "-l", revision, "agda/clients", "agda/test/refused").splitlines():
        what, path = line.split("\t")
        if (g := shards.study_of(path)) is not None:
            found[Group(g)].append(int(what.split()[3]))
    return {g: (len(v), sum(v)) for g, v in found.items()}


def reaches(revision: str) -> dict[Group, int]:
    """The bytes that each directory's check may have to read, beside the sources: its files and the study's modules that they import."""
    size = {p: int(w.split()[3]) for x in shards.git("ls-tree", "-r", "-l", revision, "agda/clients", "agda/test/refused").splitlines() for w, p in [x.split("\t")] if shards.SOURCE.search(p)}
    module = {re.sub(r"\.(agda|lagda(\.\w+)?)$", "", p.removeprefix("agda/clients/")).replace("/", "."): p for p in size if p.startswith("agda/clients/")}
    imports = defaultdict[str, list[str]](list)
    for x in shards.git("grep", "-E", "^ *(open )?import ", revision, "--", *("agda/clients", "agda/test/refused")).splitlines():
        m = re.match(r"[^:]+:([^:]+): *(?:open )?import +(\S+)", x)
        if m and m[2] in module:
            imports[m[1]].append(module[m[2]])
    own = defaultdict[Group, list[str]](list)
    for p in size:
        if (g := shards.study_of(p)) is not None:
            own[Group(g)].append(p)
    return {g: sum(size[p] for p in reached(imports, ps)) for g, ps in own.items()}


def read(place: Path, logs: Path) -> int:
    with patch.object(shards, "RECORDED", RECORDED):
        shards.read(place)
    runs, seen = margin.records(FOLDERS)
    groups, work = list[str](), list[str]()
    for x in with_jobs(seen, STUDIES):
        for job, s in sorted(x.shards.items()):
            heard, finish = hear((logs / f"{x.run.run}-{job[6:-1]}.txt").read_text(encoding="utf-8"), s.groups)
            work.append(f"{x.run.run}\t{job}\t{finish}")
            groups += [f"{x.run.run}\t{job}\t{h.group}\t{h.first:.0f}\t{h.last:.0f}" for h in heard]
    then, now, reach = listed_at(THEN), listed_at(BASE), reaches(BASE)
    x = next(x for x in seen if x.run.run == GROUP.run)
    need(shards.git("rev-parse", f"{GROUP.commit}^2").strip() == x.run.head, "the merge is of another landing")
    for name, head, lines in (
            ("groups", "run\tjob\tgroup\tfirst\tlast", groups), ("work", "run\tjob\tfinish", work),
            ("directories", "group\tthen\tnow\tbytes\treach", [f"{g}\t{then.get(g, (0, 0))[0]}\t{now.get(g, (0, 0))[0]}\t{now.get(g, (0, 0))[1]}\t{reach.get(g, 0)}" for g in sorted(then.keys() | now.keys())]),
            ("members", "landing\tpull\tcommits", margin.members_of(x, {r.head for r in runs})),
            ("landed", "run\tlanded", [f"{GROUP.run}\t{int(shards.git('show', '-s', '--format=%ct', GROUP.commit)) - int(ends.ZERO.timestamp())}"])):
        (RECORDED / f"{name}.tsv").write_text("\n".join([head, *lines]) + "\n", encoding="utf-8")
    print(f"{len(work)} study jobs with {len(groups)} directories")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "times": show_times, "why": show_why, "deals": show_deals, "sturdy": show_sturdy, "group": show_group}
    for c in commands:
        sub.add_parser(c)
    r = sub.add_parser("read")
    r.add_argument("dir", type=Path)
    r.add_argument("logs", type=Path)
    args = ap.parse_args()
    try:
        return read(args.dir, args.logs) if args.command == "read" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
