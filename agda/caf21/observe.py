#!/usr/bin/env python3
"""Nine study jobs since PR 1380 (step CAF21; doc/reports/REPORT-CAF21.md).

    observe.py rules            the analysis on small made-up cases with known answers
    observe.py runs             what was collected, and how far it is from the two triggers of CAF20
    observe.py times            longest job, waits, verdict and machine time: with eight jobs, and with nine
    observe.py why              CAF20's replay against what happened; machines apart from the dealing
    observe.py roots            the two jobs `agda-roots`: how they grow, and their room
    observe.py room             the study jobs on larger studies
    observe.py later            the runs of the evening of 29 December, after the others, and the replay on their machines
    observe.py minutes          machine time of all CI runs with study jobs, each run once
    observe.py memory           the memory of each directory, and what four at a time need
    observe.py read DIR LOGS    makes recorded/*.tsv from what caf17/collect.sh put into DIR and lines.sh into LOGS
    observe.py late DIR         makes recorded/later/*.tsv, for `later`, the same way
    observe.py heard FILE LOG   makes recorded/memory.tsv and together.tsv from watch.py's FILE and the check's LOG

It uses the landed functions of CAF14 and CAF16 to CAF20 and reads their records with its own. Nothing here asks GitHub, runs Agda
or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import math
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final
from unittest.mock import patch

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / step) for step in ("caf14", "caf16", "caf17", "caf18", "caf19", "caf20")]
import ends  # noqa: E402
import margin  # noqa: E402
import shards  # noqa: E402
import share  # noqa: E402
import split  # noqa: E402
import tail  # noqa: E402
from ends import NoVerdict, Run, clock, need  # noqa: E402
from share import EVEN, Work, clocks, lasts  # noqa: E402
from shards import LIMIT, Seen, Time, first, known, longest, quantile, show_time  # noqa: E402
from split import Group  # noqa: E402

RECORDED: Final = HERE / "recorded"
FOLDERS: Final = (*share.FOLDERS, RECORDED)
LATER: Final = RECORDED / "later"
STUDIES: Final = 9
BASE: Final = "792233c37b65f754441c27bf58c994f6867b4e09"
FILES: Final = 3250             # CAF20's triggers for the next look
SLOW: Final = 1600
NEXT: Final = tuple(g for g in share.NEXT if not g.startswith("CA33"))      # CA33 has landed
ROOTS: Final = ("agda-roots (1)", "agda-roots (2)")
WORKERS: Final = split.WORKERS
SAID: Final = ((2804, 1169, 1252), (2959, 1250, 1342))      # CAF20's replay of nine jobs: files, median and nine tenths of the longest one
MACHINE: Final = 16000          # MB of GitHub's machine


# --- The records -------------------------------------------------------------------------------------------------------------------------

def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def cohorts() -> tuple[list[Seen], list[Seen], list[Seen]]:
    """All runs with study jobs, those with eight and those with nine."""
    _, seen = margin.records(FOLDERS)
    return seen, margin.with_jobs(seen, 8), margin.with_jobs(seen, STUDIES)


def recorded_works(nine: Sequence[Seen]) -> tuple[list[Work], list[Work]]:
    """The study jobs of CAF20's runs with eight, and of these runs with nine."""
    _, before = margin.records(share.FOLDERS)
    old = share.works(margin.with_jobs(before, share.STUDIES))
    with patch.object(share, "RECORDED", RECORDED):
        return old, share.works(nine)


def seconds_of(run: Run, job: str) -> int:
    return next(j.seconds for j in first(run).jobs if j.name == job)


# --- What is shown --------------------------------------------------------------------------------------------------------------------------

def gaps(files: int, slowest: int) -> tuple[int, int]:
    """What is left to CAF20's triggers, in files and in seconds. Not above 0: the trigger is reached."""
    return FILES - files, SLOW - slowest


def show_runs() -> int:
    seen, _, nine = cohorts()
    every = [x for x in seen if x.run.studies == STUDIES]
    jobs = [j for x in every for j in x.run.jobs if j.study and not j.copied]
    print(f"{len(every)} runs with nine study jobs, {clock(every[0].run.created)} to {clock(every[-1].run.created)} UTC, {min(x.size for x in nine):,} to {max(x.size for x in nine):,} files: "
          + ", ".join(f"{n} {w}" for w, n in sorted(Counter(ends.unfit(first(x.run)) or "used" for x in every).items())))
    print("by sort: " + ", ".join(f"{n} {w}" for w, n in sorted(Counter(x.run.source for x in nine).items())))
    print(f"started again: {sum(x.run.attempts > 1 for x in every)}; study jobs stopped at the limit: {sum(map(shards.stopped, jobs))}, not successful: {', '.join(f'{x.run.run} {j.name} ({j.result} after {j.seconds} s)' for x in every for j in x.run.jobs if j.study and j.result != 'success') or 'none'}, of {len(jobs)}")
    slowest = max(j.seconds for x in nine for j in x.run.jobs if j.study)
    now = sum(d.now for d in directories().values())
    files, seconds = gaps(now, slowest)
    print(f"\nstudy files at {BASE[:8]}: {now:,}; to the trigger of {FILES:,}: {files}\nlongest study job: {slowest:,} s; to the trigger of {SLOW:,} s: {seconds}")
    print(f"the longest study job of each landing: {', '.join(f'{longest(first(x.run)).low:,.0f}' for x in nine if x.run.source == 'landing')}")
    print(f"longest share of the roots: {max(seconds_of(x.run, r) for x in nine for r in ROOTS):,} s")
    print(f"with none of {len(nine)} stopped, fewer than {tail.none_of(len(nine)):.1%} of such runs are, with {shards.SURE:.0%} certainty")
    n, at = tail.widest([x.size for x in nine], 2 * shards.NEAR)
    print(f"of like size, within {shards.NEAR} files of a middle: {n} at the most ({at:,} to {at + 2 * shards.NEAR:,} files), of the {tail.ENOUGH} needed for a tail at one size")
    return 0


MEASURES: Final[tuple[tuple[str, Callable[[Seen], Time]], ...]] = (
    *share.MEASURES[:3], ("longer share of the roots", lambda x: known(max(seconds_of(x.run, r) for r in ROOTS))), *share.MEASURES[3:])


def show_times() -> int:
    _, eight, nine = cohorts()
    print(f"seconds; eight jobs: {len(eight)} runs, {ends.spread(x.size for x in eight)} files; nine: {len(nine)} runs, {ends.spread(x.size for x in nine)} files")
    print("\tquantile\teight\tits limits\tnine\tits limits\tnine minus eight\tits limits\tnine, most")
    for name, what in MEASURES:
        a, b = ([what(x) for x in xs] for xs in (eight, nine))
        for q in (0.5, 0.9):
            print("\t".join([name, "median" if q == 0.5 else "nine tenths", *(show_time(t) for ts in (a, b) for t in (quantile(ts, q), shards.limits(ts, q))),
                             *(show_time(d, "+") for d in shards.difference(a, b, q)), show_time(quantile(b, 1))]))
    for name, xs in (("eight", eight), ("nine", nine)):
        last = Counter(tail.critical(first(x.run)).kind for x in xs)
        print(f"the deciding Agda job with {name}: " + ", ".join(f"{n} {w}" for w, n in last.most_common()))
    return 0


@dataclass(frozen=True)
class Apart:
    """The longest study job of a run: as it was, by the model, and if one of the two causes of differences were away."""
    seen: float
    model: float
    even_machines: float        # all jobs on the machine of this middle speed
    even_shares: float          # each job with the mean of the work


def apart(jobs: Mapping[str, tuple[float, float, float]], seen: float, rest: float, middle: float) -> Apart:
    """`jobs`: even seconds of the directories, seconds for the toolchain and for the sources."""
    mean = statistics.fmean(c for c, _, _ in jobs.values())
    return Apart(seen, max(lasts(c, t, s, rest) for c, t, s in jobs.values()), max(lasts(c, t, middle, rest) for c, t, _ in jobs.values()), max(lasts(mean, t, s, rest) for _, t, s in jobs.values()))


def spread_of(values: Sequence[float]) -> str:
    v = [known(x) for x in values]
    return f"{show_time(quantile(v, 0.5))}\t{show_time(quantile(v, 0.9))}\t{max(values):,.0f}"


def nearest(files: int) -> int:
    """Which of the two studies that CAF20 replayed is closer."""
    return min(range(len(SAID)), key=lambda i: abs(SAID[i][0] - files))


def show_why() -> int:
    seen, _, nine = cohorts()
    print("## CAF20's replay of nine jobs against the runs, each beside the closer of the two sizes\nreplayed files\truns\ttheir files\tmedian: replayed\tseen\tits limits\tnine tenths: replayed\tseen\tits limits")
    for i, (files, half, most) in enumerate(SAID):
        xs = [x for x in nine if nearest(x.size) == i]
        t = [longest(first(x.run)) for x in xs]
        print(f"{files:,}\t{len(xs)}\t{ends.spread(x.size for x in xs)}\t{half:,}\t{show_time(quantile(t, 0.5))}\t{show_time(shards.limits(t, 0.5))}\t{most:,}\t{show_time(quantile(t, 0.9))}\t{show_time(shards.limits(t, 0.9))}")
    print()
    old, new = recorded_works(nine)
    print("## CAF20's times of the directories, from runs with eight jobs, against the runs with nine: recorded over predicted seconds of a job")
    before, rest = share.times_of(old), statistics.median(w.rest for w in old)
    pairs = [(x, p) for x in nine if (p := share.predicted(x, before, rest)) is not None]
    ratios = [seconds_of(x.run, n) / t for x, p in pairs for n, t in p.items()]
    print(f"{len(pairs)} of {len(nine)} runs have only directories that CAF20 knew: {len(ratios)} jobs, {min(ratios):.2f} to {max(ratios):.2f}, median {statistics.median(ratios):.2f}")
    said, was = [max(p.values()) for _, p in pairs], [longest(first(x.run)).low for x, _ in pairs]
    print(f"their longest job, on their own machines: median {statistics.median(said):,.0f} s predicted, {statistics.median(was):,.0f} seen")
    own = share.from_others(new)
    print(f"by the times of the other runs with nine: {len(own)} jobs, {min(own):.2f} to {max(own):.2f}, median {statistics.median(own):.2f}")

    print(f"\n## Each job on a machine with {EVEN} s for the sources\njob\tfiles\tdirectories' own seconds\tuntil all are done\truns in which it was the longest")
    table, top = defaultdict[str, list[tuple[float, ...]]](list), Counter[str]()
    by_run = defaultdict[str, list[Work]](list)
    for w in new:
        table[w.job].append((w.shard.files, sum(t for _, t in w.spent()), w.even(w.finish)))
        by_run[w.run].append(w)
    for ws in by_run.values():
        top[max(ws, key=lambda w: w.even(w.finish)).job] += 1
    for n, v in sorted(table.items()):
        files, busy, until = (statistics.median(c) for c in zip(*v))
        print(f"{n}\t{files:,.0f}\t{busy:,.0f}\t{until:,.0f}\t{top[n]}")

    middle = statistics.median(s.sources for x in shards.usable(seen) for s in x.shards.values())
    rest = statistics.median(w.rest for w in new)
    found = [apart({w.job: (w.even(w.finish), w.shard.tools, w.shard.sources) for w in ws}, max(w.seconds for w in ws), rest, middle) for ws in by_run.values()]
    print(f"\n## The longest study job of the {len(found)} runs, with one cause away at a time\n\tmedian\tnine tenths\tmost")
    for name, values in (("as it was", [a.seen for a in found]), ("by the model, both causes", [a.model for a in found]),
                         (f"all machines alike, {middle:.0f} s for the sources: the dealing is left", [a.even_machines for a in found]), ("all jobs with the mean of the work: the machines are left", [a.even_shares for a in found])):
        print(f"{name}\t{spread_of(values)}")
    return 0


def roots_of(xs: Iterable[Seen]) -> list[list[tail.Point]]:
    return [tail.of_kind(x, "agda-roots") for x in xs]


def show_roots() -> int:
    seen, eight, nine = cohorts()
    good = shards.usable(seen)
    middle = len(nine) // 2
    print("runs\tnumber\tfiles\tshare 1, median\tmost\tshare 2, median\tmost\tlonger one, median\tnine tenths\ta share decided the run's end")
    for name, xs in (*((f"{k} study jobs", margin.with_jobs(good, k)) for k in (5, 6, 7, 8)), ("9, first half", nine[:middle]), ("9, second half", nine[middle:])):
        both = [tuple(seconds_of(x.run, r) for r in ROOTS) for x in xs]
        longer = [known(max(p)) for p in both]
        print(f"{name}\t{len(xs)}\t{min(x.size for x in xs):,} to {max(x.size for x in xs):,}\t" + "\t".join(f"{statistics.median(v):,.0f}\t{max(v):,}" for v in zip(*both))
              + f"\t{show_time(quantile(longer, 0.5))}\t{show_time(quantile(longer, 0.9))}\t{sum(not shards.cut(first(x.run)) and tail.critical(first(x.run)).kind == 'agda-roots' for x in xs)}")
    model = tail.pool(roots_of(good))
    print(f"\nA line through the {len(good)} runs: {model.line.each:+.2f} s for each file, {model.line(2963):,.0f} s at 2,963 files; the slowest job is {model.off[-1]:.2f} times the line")
    print("files\tlonger share, half of the runs\tnine tenths\truns with a share at the limit")
    for files in (2963, 3123, FILES, 3400, 3600, 3800):
        print(f"{files:,}\t{tail.slowest([model], files, 0.5):,.0f}\t{tail.slowest([model], files, 0.9):,.0f}\t{1 - tail.in_time([model], LIMIT, files):.1%}")
    return 0


def directories() -> dict[Group, share.Directory]:
    with patch.object(share, "RECORDED", RECORDED):
        return share.directories()


def show_room() -> int:
    seen, _, nine = cohorts()
    _, new = recorded_works(nine)
    with patch.multiple(share, RECORDED=RECORDED, NEXT=NEXT, NEWEST="CA33"):
        r, luck = share.replay(new), share.luck_of(seen, new)
        print(f"{len(r.now)} directories, {sum(r.files[g] for g in r.now):,.0f} files; each new one like the mean of the last round's: {r.seconds[NEXT[0]]:.0f} s, {r.files[NEXT[0]]:.1f} files")
        print("directories more\tfiles\tjobs\tlongest over mean\tlongest job, half of the runs\tnine tenths\truns with a job at the limit")
        for more in (0, 20, 37, 57):
            groups = r.grown(more)
            for k in (9, 11):
                c = clocks(split.deal(groups, k), r.seconds, k)
                print(f"{more}\t{sum(r.files[g] for g in groups):,.0f}\t{k}\t{max(c) / statistics.fmean(c):.2f}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, LIMIT):.1%}")
    return 0


def machines_of(seen: Iterable[Seen]) -> list[int]:
    return sorted(s.sources for x in seen for s in x.shards.values())


def show_later() -> int:
    seen, _, nine = cohorts()
    _, new = recorded_works(nine)
    _, everything = margin.records((*FOLDERS, LATER))      # a run in two records is refused
    known_ = {x.run.run for x in seen}
    late = [x for x in everything if x.run.run not in known_ and x.run.studies == STUDIES]
    good = shards.usable(late)
    print(f"{len(late)} runs, {clock(late[0].run.created)} to {clock(late[-1].run.created)} UTC, {ends.spread(x.size for x in good)} files: " + ", ".join(f"{n} {w}" for w, n in sorted(Counter(ends.unfit(first(x.run)) or "used" for x in late).items())))
    print("run\tsort\tfiles\tlongest study job\tseconds\tits sources\tlonger share of the roots")
    for x in good:
        j = max((j for j in x.run.jobs if j.study), key=lambda j: j.seconds)
        print(f"{x.run.run}\t{x.run.source}\t{x.size:,}\t{j.name}\t{j.seconds:,}\t{x.shards[j.name].sources}\t{max(seconds_of(x.run, r) for r in ROOTS):,}")
    slowest = max(j.seconds for x in good for j in x.run.jobs if j.study)
    files, seconds = gaps(max(x.size for x in good), slowest)
    print(f"to the triggers, from the largest of these studies and the slowest job: {files} files, {seconds} s")
    print("\nmedian\tthe 36 runs\tits limits\tlater\tits limits")
    for name, what in MEASURES[:4]:
        print("\t".join([name, *(show_time(t) for ts in ([what(x) for x in nine], [what(x) for x in good]) for t in (quantile(ts, 0.5), shards.limits(ts, 0.5)))]))
    a, b = machines_of(nine), machines_of(good)
    print(f"seconds for the sources, all study jobs\t{statistics.median(a):.0f}\t{a[0]} to {a[-1]}\t{statistics.median(b):.0f}\t{b[0]} to {b[-1]}")
    with patch.multiple(share, RECORDED=RECORDED, NEXT=NEXT, NEWEST="CA33"):
        r = share.replay(new)
        print("\nThe dealing as now, by the times of the 36 runs, on the later runs' machines only\nfiles\tjobs\tlongest job, half of the runs\tnine tenths\truns with a job at or over 1,600 s\tat the limit")
        luck = share.luck_of(late, new)
        for more in (0, 20, 37):
            groups = r.grown(more)
            for k in (9, 11):
                c = clocks(split.deal(groups, k), r.seconds, k)
                print(f"{sum(r.files[g] for g in groups):,.0f}\t{k}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, SLOW):.1%}\t{1 - luck.in_time(c, LIMIT):.1%}")
    return 0


def show_minutes() -> int:
    seen, _, nine = cohorts()
    mine = [x for x in seen if x.run.studies == STUDIES]
    print("sort\truns\tmachine minutes of all jobs\ta run, median\tof that, Agda jobs")
    total = 0
    for sort in ("change", "landing", "main"):
        xs = [x for x in mine if x.run.source == sort]
        seconds = [ends.runner_seconds(x.run) for x in xs]
        total += sum(seconds)
        agda = sum(j.seconds for x in xs for j in ends.used(x.run) if j.kind.startswith("agda"))
        print(f"{sort}\t{len(xs)}\t{sum(seconds) / 60:,.0f}\t{statistics.median(seconds) / 60:,.0f}\t{agda / 60:,.0f}")
    changes = sum(len(x.members) for x in mine if x.run.source == "landing")
    print(f"together\t{len(mine)}\t{total / 60:,.0f}")
    print(f"the {sum(x.run.source == 'landing' for x in mine)} landings hold {changes} changes; each landing's run is counted once")
    return 0


# --- Memory ------------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Watched:
    """The peaks of one local check of all study parts, in MB."""
    alone: Mapping[Group, int]          # the largest process of each directory
    together: Mapping[str, int]         # of each part: the most that its processes had at one moment
    machine: Mapping[str, int]          # and the machine, with everything else on it


def watched(lines: Iterable[str], part_of: Mapping[Group, str]) -> Watched:
    """From watch.py's lines. The line of the machine ends a moment."""
    alone, together, machine = dict[Group, int](), dict[str, int](), dict[str, int]()
    now, part = 0, ""
    for line in lines:
        _, group, _, mb, most = line.rstrip("\n").split("\t")
        if group == "-":
            if part:
                together[part], machine[part] = max(together.get(part, 0), now), max(machine.get(part, 0), int(mb))
            now, part = 0, ""
            continue
        g = Group(group)
        need(g in part_of, f"{g} belongs to no part")
        need(part in ("", part_of[g]), f"two parts at once: {part} and {part_of[g]}")
        part = part_of[g]
        now += int(mb)
        alone[g] = max(alone.get(g, 0), int(most))
    return Watched(alone, together, machine)


def any_order(peaks: Mapping[Group, int], dealing: Mapping[Group, split.Job], jobs: int) -> tuple[int, ...]:
    """Of each job: its largest directories added, as many as run at once. No order of its directories needs more."""
    return tuple(sum(sorted((mb for g, mb in peaks.items() if dealing[g] == j), reverse=True)[:WORKERS]) for j in range(jobs))


def show_memory() -> int:
    peaks = {Group(r["group"]): int(r["mb"]) for r in rows("memory.tsv")}
    now = [g for g, d in directories().items() if d.now]
    need(set(peaks) == set(now), f"not measured: {sorted(set(now) - set(peaks))[:5]}")
    top = sorted(peaks, key=lambda g: -peaks[g])
    print(f"{len(peaks)} directories, each measured once at {BASE[:8]}: the largest process {peaks[top[0]]:,} MB, median {statistics.median(peaks.values()):,.0f}\nthe ten largest: {', '.join(f'{g} {peaks[g]:,}' for g in top[:10])}")
    old = {Group(g): mb for g, mb in earlier().items()}
    same = [g for g in peaks if g in old]
    print(f"CAF12 had measured {len(same)} of them, module by module: here {min(peaks[g] / old[g] for g in same):.2f} to {max(peaks[g] / old[g] for g in same):.2f} times that, median {statistics.median(peaks[g] / old[g] for g in same):.2f}; the {len(peaks) - len(same)} others have {max(peaks[g] for g in peaks if g not in old):,} MB at the most")
    dealing = split.deal(now, STUDIES)
    bound = any_order(peaks, dealing, STUDIES)
    print("\npart\tAgda's processes at one moment, MB\tthe machine\tits four largest directories, in any order")
    for r, b in zip(rows("together.tsv"), bound, strict=True):
        print(f"{r['part']}\t{int(r['mb']):,}\t{int(r['machine']):,}\t{b:,}")
    print("\njobs\tthe four largest of one job, in any order, MB\tof a machine's 16,000")
    for k in (7, 8, 9, 10, 11):
        b_ = max(any_order(peaks, split.deal(now, k), k))
        print(f"{k}\t{b_:,}\t{b_ / MACHINE:.0%}")
    worst = sum(peaks[g] for g in top[:WORKERS])
    print(f"the four largest of all in one job, which no dealing can exceed: {worst:,} ({worst / MACHINE:.0%})")
    return 0


def earlier() -> dict[str, float]:
    """CAF12's peak of the largest module of each directory."""
    found = dict[str, float]()
    for r in split.rows(split.WHOLE):
        g = r["module"].split(".")[0]
        if "." in r["module"] and re.match(r"CA\d", g):
            found[g] = max(found.get(g, 0.0), float(r["peak MB"]))
    return found


# --- Small made-up cases --------------------------------------------------------------------------------------------------------------------------

def rules() -> int:
    a, b, c = Group("A"), Group("B"), Group("C")
    parts = {a: "studies1", b: "studies1", c: "studies2"}
    lines = ["0.0\tA\t7\t100\t150", "0.0\tB\t8\t200\t200", "0.0\t-\t-\t900\t", "0.5\tA\t7\t120\t160", "0.5\tA\t10\t5\t5", "0.5\t-\t-\t1000\t", "1.0\t-\t-\t5000\t", "1.5\tC\t9\t50\t70", "1.5\t-\t-\t800\t"]
    two = apart({"x": (100, 30, 200), "y": (300, 30, 400)}, 1111, 10, 200)
    peaks = {Group(n): mb for n, mb in zip("ABCDEFGHIJ", (1, 2, 4, 8, 16, 32, 64, 128, 256, 512))}
    return ends.report([
        ("the triggers: what is left, and when one is reached", (gaps(3000, 1500), gaps(3250, 1601)) == ((250, 100), (0, -1))),
        ("a run is compared with the replay of the closer size", [nearest(n) for n in (2700, 2881, 2882, 3000)] == [0, 0, 1, 1]),
        ("the longest job: as it was, by the model, on like machines, with like shares", two == Apart(1111, 30 + 400 + 600 + 10, 30 + 200 + 300 + 10, 30 + 400 + 400 + 10)),
        ("memory: the processes of one moment are added, those of two aren't", watched(lines, parts).together == {"studies1": 300, "studies2": 50}),
        ("memory: a directory's largest process, also between two moments", watched(lines, parts).alone == {a: 160, b: 200, c: 70}),
        ("memory: the machine counts only while a part is at work", watched(lines, parts).machine == {"studies1": 1000, "studies2": 800}),
        ("memory: a directory of no part", ends.refuses(lambda: watched(lines, {a: "studies1", c: "studies2"}))),
        ("memory: two parts at one moment", ends.refuses(lambda: watched([lines[0], lines[7]], parts))),
        ("memory in any order: the four largest of each job", any_order(peaks, split.deal(peaks, 2), 2) == (4 + 16 + 64 + 256, 8 + 32 + 128 + 512)),
        ("memory in any order: a job with fewer than four", any_order({a: 5, b: 6}, split.deal([a, b], 3), 3) == (5, 6, 0)),
        ("new directories: none that exists, and none twice", not any(g.startswith("CA33") for g in NEXT) and len(set(NEXT)) == len(NEXT) == 120 and NEXT[0] == "CA34A"),
    ])


# --- What was fetched or watched ---------------------------------------------------------------------------------------------------------------------

def write(name: str, head: str, lines: Iterable[str]) -> None:
    (RECORDED / f"{name}.tsv").write_text("\n".join([head, *lines]) + "\n", encoding="utf-8")


def read(place: Path, logs: Path) -> int:
    with patch.object(shards, "RECORDED", RECORDED):
        shards.read(place)
    _, _, nine = cohorts()
    groups, work = list[str](), list[str]()
    for x in nine:
        for job, s in sorted(x.shards.items()):
            heard, finish = share.hear((logs / f"{x.run.run}-{job[6:-1]}.txt").read_text(encoding="utf-8"), s.groups)
            work.append(f"{x.run.run}\t{job}\t{finish}")
            groups += [f"{x.run.run}\t{job}\t{h.group}\t{h.first:.0f}\t{h.last:.0f}" for h in heard]
    then, now, reach = share.listed_at(share.BASE), share.listed_at(BASE), share.reaches(BASE)
    write("groups", "run\tjob\tgroup\tfirst\tlast", groups)
    write("work", "run\tjob\tfinish", work)
    write("directories", "group\tthen\tnow\tbytes\treach", [f"{g}\t{then.get(g, (0, 0))[0]}\t{now.get(g, (0, 0))[0]}\t{now.get(g, (0, 0))[1]}\t{reach.get(g, 0)}" for g in sorted(then.keys() | now.keys())])
    print(f"{len(work)} study jobs with {len(groups)} directories")
    return 0


def late(place: Path) -> int:
    with patch.object(shards, "RECORDED", LATER):
        return shards.read(place) or 0


def heard(samples: Path, log: Path) -> int:
    last = re.findall(r"(studies\d+): \d+ sources; groups (.*): \d+ files", log.read_text(encoding="utf-8"))
    need([p for p, _ in last] == [f"studies{i + 1}" for i in range(STUDIES)], "the check didn't finish all parts")
    part_of = {Group(g): p for p, gs in last for g in gs.split()}
    with samples.open(encoding="utf-8") as f:
        w = watched(f, part_of)
    write("memory", "group\tpart\tmb", [f"{g}\t{part_of[g]}\t{mb}" for g, mb in sorted(w.alone.items())])
    write("together", "part\tmb\tmachine", [f"{p}\t{mb}\t{w.machine[p]}" for p, mb in sorted(w.together.items())])
    print(f"{len(w.alone)} directories of {len(part_of)}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "times": show_times, "why": show_why, "roots": show_roots, "room": show_room, "later": show_later, "minutes": show_minutes, "memory": show_memory}
    for c in commands:
        sub.add_parser(c)
    for name in ("read", "heard"):
        p = sub.add_parser(name)
        p.add_argument("one", type=Path)
        p.add_argument("two", type=Path)
    sub.add_parser("late").add_argument("one", type=Path)
    args = ap.parse_args()
    try:
        if args.command == "late":
            return late(args.one)
        return (read if args.command == "read" else heard)(args.one, args.two) if args.command in ("read", "heard") else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
