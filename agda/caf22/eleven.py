#!/usr/bin/env python3
"""Eleven study jobs since PR 1496, whole Agda processes, and repeated imports (step CAF22; doc/reports/REPORT-CAF22.md).

    eleven.py rules            the analysis on small made-up cases with known answers
    eleven.py runs             the completed runs with eleven jobs: times, retries, machine time, the shares of the roots
    eleven.py replay           CAF21's corrected replay against these runs, at the same sizes and on the same machines; larger studies
    eleven.py lives            whole processes around the modules that the brief names, and the memory of a job
    eleven.py repeats          what a study job checks that another directory has checked already, and the roots
    eleven.py proposal         one whole job here, before and after seven proofs moved to modules of their own (cut.py)
    eleven.py read DIR         makes recorded/{runs,jobs,shards}.tsv from what caf17/collect.sh put into DIR
    eleven.py true SAMPLES LIVES
                                makes recorded/seconds.tsv from watch.py's samples of CAF21 and lives.py's file of this step
    eleven.py modules ONE TWO  makes recorded/modules.tsv from `agda --profile=modules` of the two shares of all modules

It uses the landed functions of CAF14 and CAF16 to CAF21 and reads their records with its own. Nothing here asks GitHub, runs Agda
or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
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
sys.path[:0] = [str(HERE.parent / step) for step in ("caf14", "caf16", "caf17", "caf18", "caf19", "caf20", "caf21")]
import ends  # noqa: E402
import margin  # noqa: E402
import observe as nine  # noqa: E402
import shards  # noqa: E402
import share  # noqa: E402
import split  # noqa: E402
import tail  # noqa: E402
from ends import NoVerdict, clock, need  # noqa: E402
from share import Luck, clocks, lasts  # noqa: E402
from shards import LIMIT, Seen, Shard, first, quantile, show_time  # noqa: E402
from split import Group  # noqa: E402

RECORDED: Final = HERE / "recorded"
FOLDERS: Final = (*nine.FOLDERS, nine.LATER, RECORDED)
STUDIES: Final = 11
BASE: Final = "7e6261fac493e606c37f0c6597398a549b8a5fa4"
SLOW: Final = 1600
SAID: Final = (1220, 1328)      # CAF21 section 10, eleven jobs at 3,073 files: median and nine tenths of the longest one
QUIET: Final = Group("CA25Q")   # its proof was replaced in PR 1496
NAMED: Final = (Group("CA12F"), Group("CA33T"), Group("CA30E"))
MOVED: Final = tuple(f"{g}.Controls" for g in ("CA24K", "CA27F", "CA28P", "CA29D", "CA30E", "CA30R", "CA31D"))      # cut.py
PART: Final = "agda (studies6)"
NEWEST: Final = "CA34"          # the last round's directories
NEXT: Final = tuple(Group(f"CA{n}{c}") for n in range(35, 40) for c in share.LETTERS)

Seconds = Mapping[Group, float]


# --- The records -------------------------------------------------------------------------------------------------------------------------

def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def observed() -> tuple[list[Seen], list[Seen]]:
    """All runs with eleven study jobs, and those that were completed at the first attempt."""
    _, seen = margin.records(FOLDERS)       # a run in two records is refused
    return [x for x in seen if x.run.studies == STUDIES], margin.with_jobs(seen, STUDIES)


def before() -> tuple[list[Seen], list[share.Work]]:
    """CAF21's runs with nine jobs, and their study jobs with the order of the directories."""
    _, _, runs = nine.cohorts()
    return runs, nine.recorded_works(runs)[1]


def shared_scale(old: Seconds, new: Seconds, apart: Iterable[Group] = ()) -> float:
    """What a second of the new local run is in the old one, by the directories that both timed."""
    both = [g for g in old if g in new and g not in set(apart)]
    need(len(both) >= 3, "too few directories timed twice")
    return statistics.median(old[g] / new[g] for g in both)


def joined(old: Seconds, new: Seconds, changed: Iterable[Group] = ()) -> dict[Group, float]:
    """The old times, and the new ones of directories that are new or changed, in seconds of the old local run."""
    each, changed = shared_scale(old, new, changed), set(changed)
    return {**old, **{g: t * each for g, t in new.items() if g not in old or g in changed}}


def local_seconds() -> tuple[dict[Group, float], dict[Group, float]]:
    """From the first to the last sight of a directory's processes: CAF21's local run, and this step's."""
    found: dict[str, dict[Group, float]] = {"CAF21": {}, "CAF22": {}}
    for r in rows("seconds.tsv"):
        found[r["run"]][Group(r["group"])] = float(r["seconds"])
    return found["CAF21"], found["CAF22"]


def until(order: Sequence[Group], seconds: Seconds) -> float:
    """When a job has checked its directories, four at a time."""
    return max((r.end for r in split.schedule(order, seconds)), default=0.0)


def order_in(s: Shard) -> tuple[Group, ...]:
    """The order in which the job took its directories: its last word lists them so."""
    return tuple(map(Group, s.groups))


@dataclass(frozen=True)
class Model:
    """CAF21's corrected replay: true local times, brought to the machine with 200 s for the sources."""
    seconds: dict[Group, float]
    new: float                      # for a directory that nobody timed here
    errors: tuple[float, ...]       # of the runs with nine jobs: seen over said, ascending
    rest: float

    def said(self, s: Shard) -> float:
        order = order_in(s)
        return lasts(until(order, {g: self.seconds.get(g, self.new) for g in order}), s.tools, s.sources, self.rest)


def model() -> Model:
    old, new = local_seconds()
    _, works = before()
    each = statistics.median(w.even(w.finish) / until(order_in(w.shard), old) for w in works)
    rest = statistics.median(w.rest for w in works)
    then = {g: t * each for g, t in old.items()}
    errors = tuple(sorted(w.seconds / lasts(until(order_in(w.shard), then), w.shard.tools, w.shard.sources, rest) for w in works))
    now = {g: t * each for g, t in joined(old, new, [QUIET]).items()}
    return Model(now, statistics.fmean(t for g, t in now.items() if g.startswith(NEWEST)), errors, rest)


def study_jobs(x: Seen) -> dict[str, int]:
    return {j.name: j.seconds for j in first(x.run).jobs if j.study}


def spread(values: Sequence[float]) -> str:
    v = [shards.known(x) for x in values]
    return f"{show_time(quantile(v, 0.5))}\t{show_time(shards.limits(v, 0.5))}\t{show_time(quantile(v, 0.9))}\t{max(values):,.0f}"


# --- What is shown --------------------------------------------------------------------------------------------------------------------------

def show_runs() -> int:
    every, good = observed()
    jobs = [j for x in every for j in x.run.jobs if j.study and not j.copied]
    print(f"{len(every)} runs with eleven study jobs, {clock(every[0].run.created)} to {clock(every[-1].run.created)} UTC: " + ", ".join(f"{n} {w}" for w, n in sorted(Counter(ends.unfit(first(x.run)) or "used" for x in every).items())))
    print(f"started again: {sum(x.run.attempts > 1 for x in every)}; study jobs stopped at the limit: {sum(map(shards.stopped, jobs))}, not successful: {sum(j.result != 'success' for j in jobs)}, of {len(jobs)}")
    said = model()
    print("\nrun\tsort\tfiles\tlongest study job\tseconds\tits sources\treplay's longest, on the same machines\troots 1\troots 2\tdecided by\tverdict after\tmachine minutes")
    for x in good:
        mine = study_jobs(x)
        name = max(mine, key=lambda n: mine[n])
        print("\t".join([x.run.run, x.run.source, f"{x.size:,}", name[6:-1], f"{mine[name]:,}", str(x.shards[name].sources), f"{max(map(said.said, x.shards.values())):,.0f}",
                         *(f"{nine.seconds_of(x.run, r):,}" for r in nine.ROOTS), tail.critical(first(x.run)).kind, show_time(shards.ended(first(x.run))), f"{ends.runner_seconds(x.run) / 60:,.0f}"]))
    old, _ = before()
    late = [x for x in margin.records((nine.LATER,))[1] if ends.unfit(first(x.run)) is None and x.run.studies == nine.STUDIES]
    print(f"\nseconds; eleven: {len(good)} runs, {ends.spread(x.size for x in good)} files; nine: CAF21's {len(late)} later runs, {ends.spread(x.size for x in late)} files\n\televen: median\tits limits\tnine tenths\tmost\tnine: median\tits limits\tnine tenths\tmost")
    for what, measure in nine.MEASURES:
        print(what + "".join(f"\t{show_time(quantile(t, 0.5))}\t{show_time(shards.limits(t, 0.5))}\t{show_time(quantile(t, 0.9))}\t{show_time(quantile(t, 1))}" for xs in (good, late) for t in [[measure(x) for x in xs]]))
    top = max(max(study_jobs(x).values()) for x in good)
    roots = max(nine.seconds_of(x.run, r) for x in good for r in nine.ROOTS)
    print(f"\nto {SLOW:,} s: {SLOW - top} from the longest study job, {SLOW - roots} from the longest share of the roots; to the limit of {LIMIT:,}: {LIMIT - max(top, roots)}")
    print(f"with none of {len(good)} stopped, fewer than {tail.none_of(len(good)):.0%} of such runs are, with {shards.SURE:.0%} certainty")
    return 0


def files_at(revision: str) -> dict[Group, int]:
    return {g: n for g, (n, _) in share.listed_at(revision).items()}


def show_replay() -> int:
    _, good = observed()
    m = model()
    pairs = [(x, n, s, study_jobs(x)[n]) for x in good for n, s in sorted(x.shards.items())]
    ratio = [t / m.said(s) for _, _, s, t in pairs]
    print(f"seen over said, {len(ratio)} jobs: {min(ratio):.2f} to {max(ratio):.2f}, median {statistics.median(ratio):.2f}; with nine jobs {m.errors[0]:.2f} to {m.errors[-1]:.2f}, median {statistics.median(m.errors):.2f}")
    print("job\tseen over said, median\tseen on the even machine, median\tlongest in")
    top = Counter(max(study_jobs(x).items(), key=lambda p: p[1])[0] for x in good)
    for n in sorted({n for _, n, _, _ in pairs}, key=lambda n: int(n[13:-1])):
        mine = [(t / m.said(s), (t - s.tools - s.sources - m.rest) * share.EVEN / s.sources) for _, k, s, t in pairs if k == n]
        print(f"{n[6:-1]}\t{statistics.median(r for r, _ in mine):.2f}\t{statistics.median(e for _, e in mine):,.0f}\t{top[n]}")
    seen_, said = [max(study_jobs(x).values()) for x in good], [max(map(m.said, x.shards.values())) for x in good]
    print(f"\nlongest study job\tmedian\tits limits\tnine tenths\tmost\nseen\t{spread(seen_)}\nreplayed on the same machines\t{spread(said)}")
    machines = tuple(sorted(s.sources for x in good for s in x.shards.values()))
    late = nine.machines_of(x for x in margin.records((nine.LATER,))[1] if ends.unfit(first(x.run)) is None)
    print(f"seconds for the sources: {statistics.median(machines):.0f} ({machines[0]} to {machines[-1]}) in these runs, {statistics.median(late):.0f} ({late[0]} to {late[-1]}) in CAF21's later ones")
    count = files_at(BASE)
    size = statistics.fmean(n for g, n in count.items() if g.startswith(NEWEST))
    times = {**m.seconds, **{g: m.new for g in NEXT}}
    print(f"\nReplay of eleven jobs; new directories like the mean of {NEWEST}'s: {m.new:.0f} s, {size:.1f} files\nfiles\tmachines of\tmedian\tnine tenths\truns with a study job of {SLOW:,} s or more\tat the limit\n3,073\tCAF21 section 10\t{SAID[0]:,}\t{SAID[1]:,}")
    for more in (0, 20, 40, 60, 80):
        groups = [*count, *NEXT[:more]]
        c = clocks(split.deal(groups, STUDIES), times, STUDIES)
        for whose, those in (("these runs", machines), ("CAF21's later runs", tuple(late))):
            luck = Luck(those, m.errors, 30, m.rest)
            print(f"{sum(count.values()) + more * size:,.0f}\t{whose}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, SLOW):.1%}\t{1 - luck.in_time(c, LIMIT):.1%}")
    return 0


@dataclass(frozen=True)
class Life:
    group: Group
    file: str
    first: float
    last: float
    peak: int


def lives(name: str) -> list[Life]:
    return [Life(Group(r["group"]), r["file"], float(r["first"]), float(r["last"]), int(r["mb"])) for r in rows(name)]


def of_directories(xs: Iterable[Life]) -> dict[Group, tuple[float, int]]:
    """Seconds from the first to the last sight of each directory's processes, and its largest process."""
    found = defaultdict[Group, list[Life]](list)
    for x in xs:
        found[x.group].append(x)
    return {g: (max(x.last for x in v) - min(x.first for x in v), max(x.peak for x in v)) for g, v in found.items()}


def show_lives() -> int:
    mine = lives("lives.tsv")
    print("directory\tprocess started for\tseconds\tMB")
    for g in NAMED:
        for x in sorted((x for x in mine if x.group == g), key=lambda x: x.first):
            if x.last - x.first >= 1:
                print(f"{g}\t{x.file.removeprefix('clients/').removeprefix('test/refused/')}\t{x.last - x.first:.0f}\t{x.peak:,}")
    print("\nmodule\tseconds of its own\tits slowest definition\tseconds\tdirectories that check it")
    times = {r["module"]: r for r in rows("modules.tsv")}
    for r in rows("definitions.tsv"):
        print(f"{r['module']}\t{float(times[r['module']]['seconds']):.1f}\t{r['definition']}\t{float(r['seconds']):.1f}\t{times[r['module']]['directories']}")
    count = files_at(BASE)
    peaks = {Group(r["group"]): int(r["mb"]) for r in nine.rows("memory.tsv")}
    here = {g: mb for g, (_, mb) in of_directories(mine).items()}
    both = [g for g in here if g in peaks and g != QUIET]
    print(f"\n{len(both)} directories measured twice: here {min(here[g] / peaks[g] for g in both):.2f} to {max(here[g] / peaks[g] for g in both):.2f} times CAF21's peak")
    peaks.update({g: mb if g == QUIET else max(mb, peaks.get(g, 0)) for g, mb in here.items()})
    need(set(peaks) == set(count), f"not measured: {sorted(set(count) ^ set(peaks))[:5]}")
    bound = nine.any_order(peaks, split.deal(count, STUDIES), STUDIES)
    print(f"{len(peaks)} directories in eleven jobs: the four largest of one job have {max(bound):,} MB, {max(bound) / nine.MACHINE:.0%} of a machine (studies{bound.index(max(bound)) + 1}); the largest directory {max(peaks.values()):,}")
    return 0


@dataclass(frozen=True)
class Module:
    name: str
    seconds: float      # its own, checked once
    shares: frozenset[int]      # of the roots
    directories: int    # of the study that check it, 0 for a source

    @property
    def again(self) -> float:
        """What its repetition costs, in all study jobs."""
        return self.seconds * max(0, self.directories - 1)


def modules() -> list[Module]:
    return [Module(r["module"], float(r["seconds"]), frozenset(map(int, r["shares"].split())), int(r["directories"])) for r in rows("modules.tsv")]


def of_shares(ms: Iterable[Module]) -> tuple[float, float, float]:
    """Own seconds of share 1, of share 2, and of what both check."""
    ms = list(ms)
    a, b = (sum(m.seconds for m in ms if k in m.shares) for k in (1, 2))
    return a, b, sum(m.seconds for m in ms if len(m.shares) == 2)


def show_repeats() -> int:
    ms = modules()
    study = [m for m in ms if m.directories]
    once, all_ = sum(m.seconds for m in study), sum(m.seconds * m.directories for m in study)
    print(f"{len(study):,} modules of the study: {once:,.0f} s of their own, checked once; in all directories {sum(m.directories for m in study):,} checks and {all_:,.0f} s, of which {1 - once / all_:.0%} repeat")
    print("\nthe most costly repeats\nmodule\tseconds of its own\tdirectories\tseconds of all repeats")
    for m in sorted(study, key=lambda m: -m.again)[:12]:
        print(f"{m.name}\t{m.seconds:.1f}\t{m.directories}\t{m.again:,.0f}")
    a, b, both = of_shares(ms)
    print(f"\nthe roots: share 1 has {a:,.0f} s of modules and share 2 {b:,.0f}; {both:,.0f} are in both. Two shares can't both be under {(a + b) / 2:,.0f} with this overlap; three with the same overlap in each would have {both + (a + b - 2 * both) / 3:,.0f}")
    return 0


def saved(uses: Mapping[Group, frozenset[str]], proof: Mapping[str, float]) -> dict[Group, float]:
    """Seconds of the moved proofs that each directory no longer needs. Its own proof it still checks, in its new module."""
    return {g: sum(t for m, t in proof.items() if m in ms and m.split(".")[0] != g) for g, ms in uses.items()}


@dataclass(frozen=True)
class Pair:
    """Seconds of a job's directories before and after the move. Those that import no moved proof tell how the machine differed."""
    whole: tuple[float, float]              # from the first directory to the last
    moved: tuple[float, float]              # directories that import a moved proof, added
    others: tuple[float, float]             # the others, added

    @property
    def machine(self) -> float:
        return self.others[1] / self.others[0]

    @property
    def job(self) -> float:
        """The job's change, on a machine that didn't change."""
        return self.whole[1] / self.machine / self.whole[0] - 1

    @property
    def saved(self) -> float:
        return self.moved[0] - self.moved[1] / self.machine


def pair_of(before_: Sequence[Life], after: Sequence[Life], less: Seconds) -> Pair:
    then, now = of_directories(before_), of_directories(after)
    need(set(then) == set(now), "other directories after than before")

    def both(gs: Sequence[Group]) -> tuple[float, float]:
        return sum(then[g][0] for g in gs), sum(now[g][0] for g in gs)

    def whole(xs: Sequence[Life]) -> float:
        return max(x.last for x in xs) - min(x.first for x in xs)
    return Pair((whole(before_), whole(after)), both([g for g in then if less[g] > 0]), both([g for g in then if not less[g] > 0]))


def show_proposal() -> int:
    proof = {r["module"]: float(r["seconds"]) for r in rows("definitions.tsv") if r["module"] in MOVED}
    uses = checked_by(BASE)
    less = saved(uses, proof)
    pairs = [pair_of(lives(f"before{i}.tsv"), lives(f"after{i}.tsv"), less) for i in (1, 2)]
    here = {x.group for x in lives("before1.tsv")}
    print(f"{PART[6:-1]} here, {len(here)} directories, {sum(less[g] > 0 for g in here)} of them import a moved proof; seconds. First pair: before, then after; second pair: after, then before.\n"
          "pair\twhole job, before\tafter\tdirectories that import a moved proof\tafter\tthe others\tafter\tthe job's change, with the others alike")
    for i, p in enumerate(pairs):
        print(f"{i + 1}\t" + "\t".join(f"{t:,.0f}" for v in (p.whole, p.moved, p.others) for t in v) + f"\t{p.job:+.0%}")
    each = statistics.fmean(p.saved for p in pairs) / sum(less[g] for g in here)
    print(f"for each second that the profile gives the proofs, {each:.2f} were saved with four directories at a time")
    print("\nmodule\tseconds of the proof\tdirectories\tseconds of its repeats")
    n = Counter(m for ms in uses.values() for m in ms)
    for k, t in sorted(proof.items()):
        print(f"{k}\t{t:.1f}\t{n[k]}\t{t * (n[k] - 1):,.0f}")
    print(f"together\t{sum(proof.values()):.1f}\t\t{sum(less.values()):,.0f}")
    m, (_, good), (old, new) = model(), observed(), local_seconds()
    brought = statistics.median(m.seconds[g] / old[g] for g in old if g != QUIET) * each      # local seconds to the even machine
    size = files_at(BASE)
    dealing = split.deal(size, STUDIES)
    machines = tuple(sorted(s.sources for x in good for s in x.shards.values()))
    print(f"\nReplay at {sum(size.values()):,} files\n\tmedian\tnine tenths\tdirectories' seconds on the even machine, studies1 to {STUDIES}")
    for what, factor in (("now", 0.0), ("with the seven proofs moved", brought)):
        c = clocks(dealing, {g: t - factor * less[g] for g, t in m.seconds.items()}, STUDIES)
        luck = Luck(machines, m.errors, 30, m.rest)
        print(f"{what}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{' '.join(f'{x:.0f}' for x in c)}")
    return 0


# --- Small made-up cases --------------------------------------------------------------------------------------------------------------------------

def rules() -> int:
    a, b, c, d, e = map(Group, "ABCDE")
    old, new = {a: 10.0, b: 20.0, c: 30.0, d: 400.0}, {a: 5.0, b: 10.0, c: 15.0, d: 8.0, e: 7.0}
    mine = [Life(a, "x", 1, 5, 100), Life(a, "y", 6, 9, 300), Life(b, "z", 2, 3, 50)]
    ms = [Module("P", 5, frozenset({1}), 0), Module("Q", 7, frozenset({1, 2}), 3), Module("R", 11, frozenset({2}), 1)]
    log = "Total        1,500ms\nP.X        1,250ms\nP.Y (1ms) 5ms\nMiscellaneous  9ms\nQ   40ms\n"
    samples = ["0.0\tA\t7\t1\t1", "0.5\tA\t8\t1\t1", "0.5\t-\t-\t9\t", "2.0\tB\t9\t1\t1", "9.0\t-\t-\t9\t"]
    return ends.report([
        ("two local runs: seconds of one in the other, without what was changed", shared_scale(old, new, [d]) == 2 and shared_scale({a: 1, b: 2, c: 3, d: 50}, dict.fromkeys((a, b, c, d), 1), [d]) == 2),
        ("two local runs: too few directories in both", ends.refuses(lambda: shared_scale({a: 1, b: 1, c: 1}, {a: 1, b: 1}))),
        ("the old time stays, a new directory is brought over, a changed one replaced", joined(old, new, [d]) == {a: 10, b: 20, c: 30, d: 16, e: 14}),
        ("a job ends with its last directory, four at a time", until([a, b, c, d, e], {a: 1, b: 2, c: 3, d: 4, e: 9}) == 10),
        ("a job without directories", until([], {}) == 0),
        ("a job as the replay says it", Model({a: 100, b: 50}, 0, (1,), 7).said(Shard(3, ("A", "B"), 30, 300, "r")) == 30 + 300 + 150 + 7),
        ("a directory that nobody timed", Model({a: 100}, 120, (1,), 7).said(Shard(3, ("A", "B"), 30, 200, "r")) == 30 + 200 + 120 + 7),
        ("a directory lives from its first process to its last, with the largest peak", of_directories(mine) == {a: (8, 300), b: (1, 50)}),
        ("a repeat costs nothing the first time, nor for a source", [m.again for m in ms] == [0, 14, 0]),
        ("a moved proof is saved where it was imported, not in its own directory", saved({a: frozenset({"A.C", "B.C"}), b: frozenset({"B.C"}), c: frozenset({"C.X"})}, {"A.C": 3, "B.C": 5}) == {a: 5, b: 0, c: 0}),
        ("a pair: the machine is taken out by the directories that import nothing moved", (q := pair_of([Life(a, "", 0, 100, 1), Life(b, "", 10, 60, 1)], [Life(a, "", 5, 65, 1), Life(b, "", 5, 105, 1)], {a: 1, b: 0})) == Pair((100, 100), (100, 60), (50, 100)) and (q.machine, q.job, q.saved) == (2, -0.5, 70)),
        ("a pair of different directories", ends.refuses(lambda: pair_of([Life(a, "", 0, 1, 1)], [Life(b, "", 0, 1, 1)], {a: 1, b: 1}))),
        ("the shares of the roots, and what both check", of_shares(ms) == (12, 18, 7)),
        ("times of modules: thousands are read, and what is no module is left out", own_seconds(log) == {"P.X": 1.25, "Q": 0.04}),
        ("samples: a directory from its first sight to its last, half a second included", sights(samples) == {a: 1.0, b: 0.5}),
        ("new directories: none that exists, and none twice", len(set(NEXT)) == len(NEXT) == 100 and NEXT[0] == "CA35A"),
    ])


# --- What was fetched or measured --------------------------------------------------------------------------------------------------------------------

def write(name: str, head: str, lines: Iterable[str]) -> None:
    RECORDED.mkdir(exist_ok=True)
    (RECORDED / f"{name}.tsv").write_text("\n".join([head, *lines]) + "\n", encoding="utf-8")


def read(place: Path) -> int:
    with patch.object(shards, "RECORDED", RECORDED):
        return shards.read(place) or 0


def sights(lines: Iterable[str]) -> dict[Group, float]:
    """watch.py's samples, twice a second."""
    found = defaultdict[Group, list[float]](list)
    for line in lines:
        at, group, *_ = line.split("\t")
        if group != "-":
            found[Group(group)].append(float(at))
    return {g: max(v) - min(v) + 0.5 for g, v in found.items()}


def true(samples: Path, mine: Path) -> int:
    with samples.open(encoding="utf-8") as f:
        old = sights(f)
    new = [Life(Group(g), file, float(a), float(b), int(mb)) for g, file, a, b, mb in (x.split("\t") for x in mine.read_text(encoding="utf-8").splitlines())]
    write("lives", "group\tfile\tfirst\tlast\tmb", mine.read_text(encoding="utf-8").splitlines())
    write("seconds", "run\tgroup\tseconds", [f"{n}\t{g}\t{t:.1f}" for n, ts in (("CAF21", old), ("CAF22", {g: t for g, (t, _) in of_directories(new).items()})) for g, t in sorted(ts.items())])
    print(f"{len(old)} directories of CAF21, {len({x.group for x in new})} of this step")
    return 0


def own_seconds(log: str) -> dict[str, float]:
    """`agda --profile=modules`: what it spent in each module itself."""
    return {m[1]: int(m[2].replace(",", "")) / 1000 for m in re.finditer(r"^(\S+) +([\d,]+)ms", log, re.M) if m[1] not in ("Total", "Miscellaneous")}


def checked_by(revision: str) -> dict[Group, frozenset[str]]:
    """The study's modules that the check of each directory goes through, its own and those that its files and refused programs import."""
    paths = [p for p in shards.git("ls-tree", "-r", "--name-only", revision, "agda/clients", "agda/test/refused").splitlines() if shards.SOURCE.search(p)]
    module = {re.sub(r"\.(agda|lagda(\.\w+)?)$", "", p.removeprefix("agda/clients/")).replace("/", "."): p for p in paths if p.startswith("agda/clients/")}
    name = {p: m for m, p in module.items()}
    imports = defaultdict[str, list[str]](list)
    for x in shards.git("grep", "-E", "^ *(open )?import ", revision, "--", "agda/clients", "agda/test/refused").splitlines():
        m = re.match(r"[^:]+:([^:]+): *(?:open )?import +(\S+)", x)
        if m and m[2] in module:
            imports[m[1]].append(module[m[2]])
    own = defaultdict[Group, list[str]](list)
    for p in paths:
        if (g := shards.study_of(p)) is not None and g != split.BESIDE:
            own[Group(g)].append(p)
    return {g: frozenset(name[p] for p in share.reached(imports, ps) if p in name) for g, ps in own.items()}


def modules_of(one: Path, two: Path) -> int:
    times = [own_seconds(p.read_text(encoding="utf-8")) for p in (one, two)]
    count = Counter(m for ms in checked_by(BASE).values() for m in ms)
    names = sorted(times[0].keys() | times[1].keys())
    write("modules", "module\tseconds\tshares\tdirectories", [f"{m}\t{min(t[m] for t in times if m in t):.3f}\t{' '.join(str(i + 1) for i, t in enumerate(times) if m in t)}\t{count[m]}" for m in names])
    print(f"{len(names)} modules; {len(count.keys() - set(names))} of the study without a time")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "replay": show_replay, "lives": show_lives, "repeats": show_repeats, "proposal": show_proposal}
    for c in commands:
        sub.add_parser(c)
    sub.add_parser("read").add_argument("one", type=Path)
    makers: Mapping[str, Callable[[Path, Path], int]] = {"true": true, "modules": modules_of}
    for c in makers:
        p = sub.add_parser(c)
        p.add_argument("one", type=Path)
        p.add_argument("two", type=Path)
    args = ap.parse_args()
    try:
        return read(args.one) if args.command == "read" else makers[args.command](args.one, args.two) if args.command in makers else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
