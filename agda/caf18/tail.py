#!/usr/bin/env python3
"""The slow tail of six study jobs, and how far it is from the time limit (step CAF18; doc/reports/REPORT-CAF18.md).

    tail.py rules      the new parts on small made-up runs with known answers
    tail.py runs       what was collected, what is left out, how many runs are of like size
    tail.py tail       waiting, deciding job, whole run and machine time, with limits for the slowest tenth; room below the limit
    tail.py group      the landings of several changes: each run once, with the changes' own runs
    tail.py read DIR   makes recorded/*.tsv from what CAF17's collect.sh put into DIR

The runs are CAF17's landed records and this folder's newer ones. Everything about one run is worked out by the landed functions
of CAF16 and CAF17. Nothing here asks GitHub, runs Agda or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import math
import random
import re
import statistics
import sys
from bisect import bisect_right
from collections import Counter
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final
from unittest.mock import patch

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "caf16"), str(HERE.parent / "caf17")]
import ends  # noqa: E402
import shards  # noqa: E402
from ends import Job, NoVerdict, Run, clock, need, runner_seconds  # noqa: E402
from shards import LIMIT, Seen, Time, at_least, cut, first, known, longest, quantile, show_time, usable  # noqa: E402

RECORDED: Final = HERE / "recorded"
STUDIES: Final = 6
ENOUGH: Final = 36          # runs that give the slowest tenth an upper limit, by CAF17
LATER: Final = 2900         # files at which CAF17 wanted another look
DRAWS: Final = 2000


# --- Runs of like size ---------------------------------------------------------------------------------------------------------

def widest(sizes: Sequence[int], width: int) -> tuple[int, int]:
    """The most runs whose sizes differ by at most so many files, and the smallest size among them."""
    return max(((sum(s <= t <= s + width for t in sizes), s) for s in sizes), key=lambda x: (x[0], x[1]))


def narrowest(sizes: Sequence[int], runs: int) -> tuple[int, int] | None:
    """The least width that holds so many runs, and the smallest size in it."""
    ordered = sorted(sizes)
    return min(((ordered[i + runs - 1] - s, s) for i, s in enumerate(ordered[:len(ordered) - runs + 1])), default=None)


# --- Runs of any size, brought to one size ----------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Point:
    """A run's size and its time. All times here have an end: `points` refuses others."""
    files: int
    seconds: float


def points(runs: Sequence[Seen], what: Callable[[Run], Time]) -> list[Point]:
    made = [(x.size, what(first(x.run))) for x in runs]
    need(all(t.low == t.high for _, t in made), "a time without an end: no line can be drawn through it")
    return [Point(s, t.low) for s, t in made]


def brought(sample: Sequence[Point], files: int) -> list[Time]:
    """What each run would have taken with so many files, if it stays as far from the line through all, as a share of it."""
    line = ends.line([(p.files, p.seconds) for p in sample])
    return [known(p.seconds * line(files) / line(p.files)) for p in sample]


def bounds(sample: Sequence[Point], files: int, q: float, sure: float = shards.SURE) -> tuple[float, float, float]:
    """The quantile at that size, with limits from drawing the runs again and a new line through each draw (a fixed seed)."""
    def at(points: Sequence[Point]) -> float:
        return quantile(brought(points, files), q).low
    rng = random.Random(18)
    drawn = list[float]()
    while len(drawn) < DRAWS:
        some = rng.choices(sample, k=len(sample))
        if len({p.files for p in some}) > 1:
            drawn.append(at(some))
    drawn.sort()
    out = int(DRAWS * (1 - sure) / 2)
    return at(sample), drawn[out], drawn[-1 - out]


def none_of(n: int, sure: float = shards.SURE) -> float:
    """If none of n independent runs did it, the largest share of all runs that may do it, with this certainty."""
    return float(1 - (1 - sure) ** (1 / n))


# --- Single jobs, for the tail ------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Pool:
    """Jobs of one kind, of which every run has so many: how long they take, by size, and how far each was from that, as a share."""
    each: int
    line: ends.Line
    off: tuple[float, ...]      # in order

    def within(self, seconds: float, files: int) -> float:
        """The share of jobs that take at most so long."""
        return bisect_right(self.off, seconds / self.line(files) + 1e-12) / len(self.off)


def pool(sample: Sequence[Sequence[Point]]) -> Pool:
    """Of each run, its jobs of the kind. The line goes through the runs' means."""
    each = {len(jobs) for jobs in sample}
    need(len(each) == 1, "runs with other numbers of jobs")
    line = ends.line([(jobs[0].files, sum(p.seconds for p in jobs) / len(jobs)) for jobs in sample])
    return Pool(each.pop(), line, tuple(sorted(p.seconds / line(p.files) for jobs in sample for p in jobs)))


def in_time(pools: Sequence[Pool], seconds: float, files: int) -> float:
    """The share of runs whose jobs all take at most so long, if the jobs of a run get their machines independently."""
    return math.prod(p.within(seconds, files) ** p.each for p in pools)


def slowest(pools: Sequence[Pool], files: int, q: float) -> float:
    """The time that the longest job of so large a share of the runs doesn't exceed."""
    return min(v for p in pools for o in p.off if in_time(pools, v := o * p.line(files), files) >= q)


def shared(p: Pool, setup: float, each: int) -> Pool:
    """If so many jobs shared the same work. Each still pays the setup."""
    k = p.each / each
    return Pool(each, ends.Line(setup + (p.line.at_zero - setup) * k, p.line.each * k), p.off)


def of_kind(x: Seen, kind: str) -> list[Point]:
    return [Point(x.size, j.seconds) for j in first(x.run).jobs if (j.study if kind == "study" else j.kind == kind)]


# --- One run ------------------------------------------------------------------------------------------------------------------------

def critical(run: Run) -> Job:
    """The last Agda job on the path that decided when the run ended, before the verdicts."""
    legs = [leg.name for leg in ends.path(run) if leg.name.startswith("agda") and leg.name != "agda-verdict"]
    need(bool(legs), f"run {run.run}: no Agda job decided")
    return next(j for j in run.jobs if j.name == legs[-1])


def decided(run: Run) -> Time:
    """Its time. If the limit stopped a study job, the deciding job would have ended after that."""
    return longest(run) if cut(run) else known(critical(run).seconds)


# --- A landing of several changes ------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Bill:
    """Machine seconds of a landing, by run. Every run is in one place only."""
    group: Mapping[str, int]
    last: Mapping[str, int]         # on the commits that landed, the changes' own
    earlier: Mapping[str, int]      # on older commits of the changes

    @property
    def total(self) -> int:
        return sum(sum(part.values()) for part in (self.group, self.last, self.earlier))


def bill(landing: Seen, commits: Mapping[str, Sequence[str]], runs: Sequence[Run]) -> Bill:
    """`commits`: of each change, its commits, the one that landed first."""
    last = {c[0] for c in commits.values()}
    older = {x for c in commits.values() for x in c[1:]} - last
    need(last == set(landing.members), f"landing {landing.run.run}: other changes")
    own = [r for r in runs if r.source == "change"]
    made = Bill({landing.run.run: runner_seconds(landing.run)}, *({r.run: runner_seconds(r) for r in own if r.head in heads} for heads in (last, older)))
    need(len({*made.group, *made.last, *made.earlier}) == len(made.group) + len(made.last) + len(made.earlier), "a run in two places")
    return made


# --- The records ------------------------------------------------------------------------------------------------------------------------

def both() -> tuple[list[Run], list[Seen]]:
    """CAF17's records and the newer ones. They don't overlap."""
    runs, seen = shards.records()
    with patch.object(shards, "RECORDED", RECORDED):
        more, newer = shards.records()
    need(not {r.run for r in runs} & {r.run for r in more}, "a run in both records")
    return [*runs, *more], [*seen, *newer]


def six(seen: Sequence[Seen]) -> list[Seen]:
    return [x for x in seen if x.run.studies == STUDIES]


def show_runs() -> int:
    _, seen = both()
    mine = six(seen)
    good = usable(mine)
    jobs = [j for x in mine for j in x.run.jobs if j.study and not j.copied]
    print(f"{len(mine)} runs with six study jobs, {clock(mine[0].run.created)} to {clock(mine[-1].run.created)} UTC, {min(x.size for x in good)} to {max(x.size for x in good)} files: "
          + ", ".join(f"{n} {w}" for w, n in sorted(Counter("stopped at the limit" if cut(first(x.run)) else ends.unfit(first(x.run)) or "used" for x in mine).items())))
    print("by sort: " + ", ".join(f"{n} {w}" for w, n in sorted(Counter(x.run.source for x in good).items())))
    print(f"started again: {sum(x.run.attempts > 1 for x in mine)}; study jobs cancelled: {sum(j.result == 'cancelled' and not shards.stopped(j) for j in jobs)}, failed: {sum(j.result == 'failure' and not shards.stopped(j) for j in jobs)}, stopped at the limit: {sum(map(shards.stopped, jobs))}, of {len(jobs)}")
    print(f"longest study job: {max(j.seconds for j in jobs if j.result == 'success'):,} s")
    sizes = [x.size for x in good]
    n, at = widest(sizes, 2 * shards.NEAR)
    print(f"of like size, within {shards.NEAR} files of a middle: {n} at the most ({at} to {at + 2 * shards.NEAR} files); {ENOUGH - n} fewer than the {ENOUGH} needed")
    found = narrowest(sizes, ENOUGH)
    if found is not None:
        print(f"{ENOUGH} runs lie within {found[0]} files ({found[1]} to {sum(found)})")
    return 0


MEASURES: Final[tuple[tuple[str, Callable[[Run], Time]], ...]] = (
    ("longest study job", longest), ("deciding Agda job", decided), ("whole run, to its verdict", shards.ended), ("machine time of the Agda jobs", shards.machine))


def show_tail() -> int:
    _, seen = both()
    good = usable(six(seen))
    now = max(x.size for x in good)
    print("## Waiting for a machine, all sizes: seconds\n\tmedian\tits limits\tnine tenths\tits limits\tmost")
    waits: tuple[tuple[str, Callable[[Run], Time]], ...] = (("longest wait of an Agda job", shards.waited), ("waiting on the deciding path", shards.held))
    for name, what in waits:
        ts = [what(first(x.run)) for x in good]
        print("\t".join([name, *(show_time(t) for q in (0.5, 0.9) for t in (quantile(ts, q), shards.limits(ts, q))), show_time(quantile(ts, 1))]))
    print("\n## The deciding Agda job")
    print(", ".join(f"{n} {w}" for w, n in Counter("stopped" if cut(first(x.run)) else critical(first(x.run)).kind for x in good).most_common()))
    found = narrowest([x.size for x in good], ENOUGH)
    if found is not None:
        near = [x for x in good if found[1] <= x.size <= sum(found)]
        print(f"\n## The {len(near)} runs of {found[1]} to {sum(found)} files, as they were: seconds\n\tmedian\tits limits\tnine tenths\tits limits\tmost")
        for name, what in MEASURES:
            ts = [what(first(x.run)) for x in near]
            print("\t".join([name, *(show_time(t) for q in (0.5, 0.9) for t in (quantile(ts, q), shards.limits(ts, q))), show_time(quantile(ts, 1))]))
    for label, runs in ((f"All {len(good)} runs", good), ("Without the runs of `main`, which check a landing's files again", [x for x in good if x.run.source != "main"])):
        print(f"\n## {label}, brought to one size by the line through them: seconds (limits)\n\tfor each file\tfiles\tmedian\tnine tenths\tthe worst seen")
        for name, what in MEASURES:
            sample = points(runs, what)
            line = ends.line([(p.files, p.seconds) for p in sample])
            for files in (now, LATER):
                cells = ["{:,.0f} ({:,.0f} to {:,.0f})".format(*bounds(sample, files, q)) for q in (0.5, 0.9)]
                print("\t".join([name, f"{line.each:+.2f}", f"{files:,}", *cells, show_time(quantile(brought(sample, files), 1))]))
    print(f"\n## Every kind of Agda job, against the limit of {LIMIT:,} s\n\tjobs\tmedian\tmost\tfor each file\tline at {now:,}\tline at {LATER:,}")
    for kind in ("study", "agda-roots"):
        jobs = [of_kind(x, kind) for x in good]
        line, all_ = pool(jobs).line, [known(p.seconds) for run in jobs for p in run]
        print("\t".join([kind, str(len(all_)), show_time(quantile(all_, 0.5)), show_time(quantile(all_, 1)), f"{line.each:+.2f}", f"{line(now):,.0f}", f"{line(LATER):,.0f}"]))
    others = [j.seconds for x in good for j in first(x.run).jobs if j.kind.startswith("agda") and j.kind != "agda-roots" and not j.study]
    print(f"others\t{len(others)}\t{show_time(quantile(list(map(known, others)), 0.5))}\t{max(others)}")

    pairs = [(of_kind(x, "study"), of_kind(x, "agda-roots")) for x in good]
    study, roots = (pool([p[k] for p in pairs]) for k in (0, 1))
    over = sum(longest(first(x.run)).low > slowest([study], x.size, 0.9) for x in good)
    print(f"\n## Runs with a job at the limit, by the {len(study.off)} study jobs and {len(roots.off)} of `agda-roots`\ncheck: the longest study job of {over} runs of {len(good)} is above what the model gives for nine tenths; expected {len(good) / 10:.0f}")
    print(f"the slowest study job was at {study.off[-1]:.2f} times the line, the slowest of `agda-roots` at {roots.off[-1]:.2f}")
    rng = random.Random(18)
    drawn = [tuple(pool([p[k] for p in some]) for k in (0, 1)) for some in (rng.choices(pairs, k=len(pairs)) for _ in range(DRAWS)) if len({p[0][0].files for p in some}) > 1]
    setup = statistics.median(z.tools + z.sources for x in good for z in x.shards.values())
    seven = shared(study, setup, STUDIES + 1)
    print(f"a study job's setup, median: {setup:.0f} s")
    print("files\tlongest job, median\tnine tenths\truns with a job at the limit\tits limits\twith seven study jobs: nine tenths\truns with a job at the limit")
    for files in (now, *range(2600, 3300, 100)):
        shares = sorted(1 - in_time(d, LIMIT, files) for d in drawn)
        cut_ = int(len(shares) * (1 - shards.SURE) / 2)
        print(f"{files:,}\t{slowest([study, roots], files, 0.5):,.0f}\t{slowest([study, roots], files, 0.9):,.0f}\t{1 - in_time([study, roots], LIMIT, files):.1%}\t{shares[cut_]:.1%} to {shares[-1 - cut_]:.1%}\t{slowest([seven, roots], files, 0.9):,.0f}\t{1 - in_time([seven, roots], LIMIT, files):.1%}")
    print(f"\nno run of {len(good)} was stopped: with {shards.SURE:.0%} certainty fewer than {none_of(len(good)):.1%} of such runs are")
    return 0


def show_group() -> int:
    runs, seen = both()
    with (RECORDED / "members.tsv").open(encoding="utf-8", newline="") as f:
        listed = list(csv.DictReader(f, delimiter="\t"))
    print("landing\tformed\tchanges\tits run\tthe changes' last runs\ttheir earlier runs\ttogether\tif the landing's run is charged to each change")
    for x in six(seen):
        mine = {r["pull"]: r["commits"].split() for r in listed if r["landing"] == x.run.run}
        if len(mine) < 2:
            continue
        b = bill(x, mine, runs)
        more = b.total + sum(b.group.values()) * (len(mine) - 1)
        print(f"{x.run.run}\t{clock(x.run.created)}\t{' '.join(f'#{p}' for p in mine)}\t{sum(b.group.values()):,}\t{sum(b.last.values()):,} ({len(b.last)})\t{sum(b.earlier.values()):,} ({len(b.earlier)})\t{b.total:,}\t{more:,}")
    return 0


# --- Small made-up runs -----------------------------------------------------------------------------------------------------------------

def rules() -> int:
    def run(name: str, *studies: tuple[int, str], roots: int = 50, source: str = "change", head: str = "") -> Run:
        made = [*(Job(f"agda (studies{i + 1})", 1, 10, 20, 20 + s, r) for i, (s, r) in enumerate(studies)), Job("agda-roots (1)", 1, 10, 25, 25 + roots, "success")]
        verdict = Job("agda-verdict", 1, 25 + roots, 27 + roots, 29 + roots, "success")
        after = max(j.ended or 0 for j in (*made, verdict))
        verdicts = (verdict, Job(ends.VERDICT, 1, after, after + 1, after + 5, "success"))
        return Run(name, "CI", source, 0, True, (Job("changes", 1, 0, 5, 10, "success"), *made, *verdicts), head)

    def seen(r: Run, *members: str, files: int = 9) -> Seen:
        return Seen(r, files, {}, (), members)
    ok = "success"
    fine, roots, killed = run("1", (900, ok), (1000, ok)), run("2", (900, ok), roots=1200), run("3", (900, ok), (1801, "cancelled"))
    straight = [Point(100, 200.0), Point(200, 400.0), Point(300, 600.0)]
    wide = [Point(100 + 10 * i, (200 + 20 * i) * (1.5 if i % 5 == 0 else 1.0)) for i in range(40)]
    rough = [Point(100 + 10 * i, 200 + 20 * i + i * i % 37) for i in range(40)]
    a, b, a0, other = run("4", (100, ok), head="a"), run("5", (200, ok), head="b"), run("6", (300, ok), head="a0"), run("7", (400, ok), head="c")
    two = pool([[Point(100, 100), Point(100, 300)], [Point(200, 400), Point(200, 400)], [Point(300, 300), Point(300, 900)]])
    landing = seen(run("8", (500, ok), source="landing", head="m"), "a", "b")
    echo = run("9", (500, ok), source="main", head="a")
    paid = bill(landing, {"1": ["a", "a0"], "2": ["b"]}, [a, b, a0, other, landing.run, echo])
    return ends.report([
        ("like size: the most runs within a width", widest([1, 5, 6, 7, 20], 2) == (3, 5)),
        ("like size: the edge counts", widest([10, 60, 61], 50)[0] == 2),
        ("like size: the least width for so many runs", narrowest([1, 5, 6, 7, 20], 3) == (2, 5)),
        ("like size: too few runs", narrowest([1, 2], 3) is None),
        ("brought to one size: runs on the line land on it", brought(straight, 400) == [known(800)] * 3),
        ("brought to one size: a run stays as far off as a share", max(t.low for t in brought(wide, 1000)) / quantile(brought(wide, 1000), 0.5).low == 1.5),
        ("a time without an end isn't drawn into a line", ends.refuses(lambda: points([seen(killed)], longest))),
        ("a time with an end is", points([seen(fine, files=7)], longest) == [Point(7, 1000)]),
        ("limits: the same each time, around the quantile", bounds(rough, 300, 0.5) == bounds(rough, 300, 0.5) and bounds(wide, 300, 0.9)[1] <= bounds(wide, 300, 0.9)[0] <= bounds(wide, 300, 0.9)[2]),
        ("limits: no scatter, no width", bounds(straight * 9, 400, 0.9) == (800, 800, 800)),
        ("none of 63: fewer than 4.7% in truth", 0.046 < none_of(63) < 0.047 and none_of(1) == 0.95),
        ("a kind of job: its line and how far off its jobs were", (two.each, two.line(100), two.off) == (2, 200, (0.5, 0.5, 1.0, 1.0, 1.5, 1.5))),
        ("a kind of job: other numbers of jobs", ends.refuses(lambda: pool([[Point(1, 1)], [Point(2, 1), Point(2, 2)]]))),
        ("jobs in time: the edge counts", [two.within(t, 100) for t in (99, 100, 200, 299, 300)] == [0, 1 / 3, 2 / 3, 2 / 3, 1]),
        ("runs in time: all of their jobs", math.isclose(in_time([two], 200, 100), (2 / 3) ** 2) and math.isclose(in_time([two, two], 200, 100), (2 / 3) ** 4)),
        ("runs in time: the study grows", in_time([two], 300, 100) == 1 and in_time([two], 300, 200) == (1 / 3) ** 2),
        ("the longest job of a run, by its jobs", (slowest([two], 100, 0.4), slowest([two], 100, 0.5)) == (200, 300)),
        ("more jobs share the work, not the setup", (shared(two, 50, 4).each, shared(two, 50, 4).line(100), shared(two, 50, 2).line(300)) == (4, 125, 600)),
        ("the deciding job: a study job", critical(fine).name == "agda (studies2)" and decided(fine) == known(1000)),
        ("the deciding job: a share of the roots", critical(roots).name == "agda-roots (1)" and decided(roots) == known(1200) and longest(roots) == known(900)),
        ("the deciding job: stopped at the limit", decided(killed) == at_least(1801)),
        ("a landing: each run in one place", (dict(paid.group), dict(paid.last), dict(paid.earlier)) == ({"8": runner_seconds(landing.run)}, {"4": runner_seconds(a), "5": runner_seconds(b)}, {"6": runner_seconds(a0)})),
        ("a landing: the total is that of its runs, once each", paid.total == sum(map(runner_seconds, (landing.run, a, b, a0)))),
        ("a landing: other changes than it says", ends.refuses(lambda: bill(landing, {"1": ["a"]}, [a]))),
        ("a landing: a commit of two changes counts once, as the one that landed", not bill(landing, {"1": ["a"], "2": ["b", "a"]}, [a, b]).earlier),
    ])


# --- What collect.sh fetched ----------------------------------------------------------------------------------------------------------------

def read(place: Path) -> int:
    with patch.object(shards, "RECORDED", RECORDED):
        shards.read(place)
    runs, seen = both()
    recorded, members = {r.head for r in runs}, list[str]()
    for x in six(seen):
        if x.run.source != "landing" or len(x.members) < 2:
            continue
        for line in shards.git("log", "--first-parent", "--merges", "--format=%P %s", f"-{len(x.members) + 1}", x.run.head).splitlines():
            m = re.match(r"(\w{40}) (\w{40}) Merge pull request #(\d+) ", line)
            if m and m[2] in x.members:
                commits = [c for c in shards.git("rev-list", "--first-parent", m[2], f"^{m[1]}").split() if c == m[2] or c in recorded]
                members.append(f"{x.run.run}\t{m[3]}\t{' '.join(commits)}")
    (RECORDED / "members.tsv").write_text("\n".join(["landing\tpull\tcommits", *members]) + "\n", encoding="utf-8")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "tail": show_tail, "group": show_group}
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
