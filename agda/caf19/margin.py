#!/usr/bin/env python3
"""Seven study jobs: did CAF18's estimate hold, and how much room is left (step CAF19; doc/reports/REPORT-CAF19.md).

    margin.py rules      the new parts on small made-up runs with known answers
    margin.py runs       what was collected, what is left out, how many runs are of like size
    margin.py times      waiting, longest and deciding job, whole run and machine time; seven jobs against six at like size
    margin.py room       CAF18's estimate against the runs since, and a new one with seven and with eight study jobs
    margin.py group      the landings of several changes: each run once, with the changes' own runs
    margin.py read DIR   makes recorded/*.tsv from what CAF17's collect.sh put into DIR

The runs are the landed records of CAF17 and CAF18 and this folder's newer ones. Everything about one run is worked out by the landed
functions of CAF16 to CAF18. Nothing here asks GitHub, runs Agda or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import random
import re
import statistics
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Mapping, Sequence
from pathlib import Path
from typing import Final
from unittest.mock import patch

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / step) for step in ("caf16", "caf17", "caf18")]
import ends  # noqa: E402
import shards  # noqa: E402
import tail  # noqa: E402
from ends import Job, NoVerdict, Run, clock, need  # noqa: E402
from shards import LIMIT, Seen, Time, cut, first, known, longest, quantile, show_time, usable  # noqa: E402
from tail import Point, Pool, in_time, pool, shared, slowest  # noqa: E402

RECORDED: Final = HERE / "recorded"
FOLDERS: Final = (shards.RECORDED, tail.RECORDED, RECORDED)
STUDIES: Final = 7
DRAWS: Final = 1000


# --- The records ------------------------------------------------------------------------------------------------------------------------

def joined(parts: Iterable[tuple[list[Run], list[Seen]]]) -> tuple[list[Run], list[Seen]]:
    """Records of times that follow each other. A run in two of them would count twice."""
    runs, seen = list[Run](), list[Seen]()
    for more, newer in parts:
        need(not {r.run for r in runs} & {r.run for r in more}, "a run in two records")
        runs += more
        seen += newer
    return runs, seen


def records(folders: Sequence[Path] = FOLDERS) -> tuple[list[Run], list[Seen]]:
    def of(folder: Path) -> tuple[list[Run], list[Seen]]:
        with patch.object(shards, "RECORDED", folder):
            return shards.records()
    return joined(map(of, folders))


def with_jobs(seen: Iterable[Seen], studies: int) -> list[Seen]:
    return [x for x in usable(seen) if x.run.studies == studies]


# --- The estimate ------------------------------------------------------------------------------------------------------------------------

Kinds = tuple[list[Point], list[Point]]     # of one run: its study jobs, its jobs for the roots


def kinds(x: Seen) -> Kinds:
    return tail.of_kind(x, "study"), tail.of_kind(x, "agda-roots")


def pools(runs: Sequence[Kinds], studies: int) -> tuple[Pool, Pool]:
    """CAF18's pools, but the runs may have had other numbers of study jobs, if those are `redealt`."""
    line = ends.line([(jobs[0].files, sum(p.seconds for p in jobs) / len(jobs)) for jobs, _ in runs])
    return Pool(studies, line, tuple(sorted(p.seconds / line(p.files) for jobs, _ in runs for p in jobs))), pool([r[1] for r in runs])


def redealt(run: Kinds, setup: float, studies: int) -> Kinds:
    """The run's study jobs, each as long as if so many shared the work. There are as many as before, for `pools`."""
    share = len(run[0]) / studies
    return [Point(p.files, setup + (p.seconds - setup) * share) for p in run[0]], run[1]


def as_if(p: tuple[Pool, Pool], setup: float, studies: int) -> list[Pool]:
    return [shared(p[0], setup, studies), p[1]]


def above(runs: Sequence[Seen], model: Sequence[Pool], what: Callable[[Run], Time], q: float) -> int:
    """How many runs took longer than what the model gives for this share of them. Expected: the rest."""
    return sum(what(first(x.run)).low > slowest(model, x.size, q) for x in runs)


def any_longest(run: Run) -> Time:
    """The longest Agda job of all, a study job or a share of the roots."""
    if cut(run):
        return longest(run)
    return known(max(j.seconds for j in run.jobs if j.study or j.kind == "agda-roots"))


# --- What is shown ------------------------------------------------------------------------------------------------------------------------

def show_runs() -> int:
    _, seen = records()
    mine = [x for x in seen if x.run.studies == STUDIES]
    good = with_jobs(seen, STUDIES)
    jobs = [j for x in mine for j in x.run.jobs if j.study and not j.copied]
    print(f"{len(mine)} runs with seven study jobs, {clock(mine[0].run.created)} to {clock(mine[-1].run.created)} UTC, {min(x.size for x in good)} to {max(x.size for x in good)} files: "
          + ", ".join(f"{n} {w}" for w, n in sorted(Counter("stopped at the limit" if cut(first(x.run)) else ends.unfit(first(x.run)) or "used" for x in mine).items())))
    print("by sort: " + ", ".join(f"{n} {w}" for w, n in sorted(Counter(x.run.source for x in good).items())))
    print(f"started again: {sum(x.run.attempts > 1 for x in mine)}; study jobs cancelled: {sum(j.result == 'cancelled' and not shards.stopped(j) for j in jobs)}, failed: {sum(j.result == 'failure' and not shards.stopped(j) for j in jobs)}, stopped at the limit: {sum(map(shards.stopped, jobs))}, of {len(jobs)}")
    print(f"longest study job: {max(j.seconds for j in jobs if j.result == 'success'):,} s; longest share of the roots: {max(j.seconds for x in good for j in x.run.jobs if j.kind == 'agda-roots'):,} s")
    n, at = tail.widest([x.size for x in good], 2 * shards.NEAR)
    print(f"of like size, within {shards.NEAR} files of a middle: {n} at the most ({at} to {at + 2 * shards.NEAR} files), of the {tail.ENOUGH} needed")
    print(f"with none of {len(good)} stopped, fewer than {tail.none_of(len(good)):.1%} of such runs are, with {shards.SURE:.0%} certainty")
    print(f"runs of the same window with six study jobs: {sum(x.run.studies == 6 and x.run.created >= mine[0].run.created - 3600 for x in seen)}")
    return 0


MEASURES: Final[tuple[tuple[str, Callable[[Run], Time]], ...]] = (
    ("longest wait of an Agda job", shards.waited), ("waiting on the deciding path", shards.held), ("longest study job", longest), ("deciding Agda job", tail.decided),
    ("whole run, to its verdict", shards.ended), ("machine time of the Agda jobs", shards.machine))


def show_times() -> int:
    _, seen = records()
    good = with_jobs(seen, STUDIES)
    print(f"## The {len(good)} runs with seven study jobs, {min(x.size for x in good)} to {max(x.size for x in good)} files: seconds\n\tmedian\tits limits\tnine tenths\tits limits\tmost")
    for name, what in MEASURES:
        ts = [what(first(x.run)) for x in good]
        print("\t".join([name, *(show_time(t) for q in (0.5, 0.9) for t in (quantile(ts, q), shards.limits(ts, q))), show_time(quantile(ts, 1))]))
    print("the deciding Agda job: " + ", ".join(f"{n} {w}" for w, n in Counter("stopped" if cut(first(x.run)) else tail.critical(first(x.run)).kind for x in good).most_common()))
    old, new = shards.alike(with_jobs(seen, 6), good)
    print(f"\n## Like size, within {shards.NEAR} files of a run of the other kind: {len(old)} runs with six ({ends.spread(x.size for x in old)} files), {len(new)} with seven ({ends.spread(x.size for x in new)})\n\tsix, median\tits limits\tseven, median\tits limits\tseven minus six\tits limits")
    for name, what in MEASURES:
        a, b = ([what(first(x.run)) for x in xs] for xs in (old, new))
        print("\t".join([name, *(show_time(t) for ts in (a, b) for t in (quantile(ts, 0.5), shards.limits(ts, 0.5))), *(show_time(d, "+") for d in shards.difference(a, b, 0.5))]))
    return 0


def show_room() -> int:
    _, seen = records()
    six, seven = with_jobs(seen, 6), with_jobs(seen, STUDIES)
    before = with_jobs(records(FOLDERS[:2])[1], 6)      # what CAF18 had
    setup = statistics.median(z.tools + z.sources for x in before for z in x.shards.values())
    said = as_if(pools([kinds(x) for x in before], 6), setup, STUDIES)
    print(f"## CAF18's estimate for seven study jobs, made before any ran, against the {len(seven)} runs since\nlonger than it says for\tthe longest study job\tthe longest of these and the roots\texpected\tit says, at the median size\tit was")
    for q, name in ((0.5, "half of the runs"), (0.9, "nine tenths")):
        told, was = (statistics.median(ts) for ts in ([slowest(said, x.size, q) for x in seven], [quantile([any_longest(first(x.run)) for x in seven], q).low]))
        print(f"{name}\t{above(seven, said[:1], longest, q)}\t{above(seven, said, any_longest, q)}\t{len(seven) * (1 - q):.0f}\t{told:,.0f}\t{was:,.0f}")
    late = [z.tools + z.sources for x in seven for z in x.shards.values()]
    print(f"a study job's setup, median: {setup:.0f} s then, {statistics.median(late):.0f} s since")

    now = max(x.size for x in seven)
    everything = [redealt(kinds(x), setup, STUDIES) for x in [*six, *seven]]
    for label, runs in ((f"All {len(everything)} runs, those with six study jobs redealt to seven", everything), (f"The {len(seven)} runs with seven alone", [kinds(x) for x in seven])):
        model = pools(runs, STUDIES)
        print(f"\n## {label}: seconds\n\tjobs\tfor each file\tline at {now:,}\tslowest, times the line")
        for name, p in zip(("study", "agda-roots"), model):
            print(f"{name}\t{len(p.off)}\t{p.line.each:+.2f}\t{p.line(now):,.0f}\t{p.off[-1]:.2f}")
        rng = random.Random(19)
        drawn = [pools(some, STUDIES) for some in (rng.choices(runs, k=len(runs)) for _ in range(DRAWS)) if len({r[0][0].files for r in some}) > 1]
        print("files\tlongest job, nine tenths\truns with a job at the limit\tits limits\tof that, by the roots alone\twith eight study jobs: nine tenths\truns with a job at the limit\tits limits")
        for files in (now, *range(2800, 3500, 100)):
            cells = [f"{files:,}"]
            for studies in (STUDIES, STUDIES + 1):
                mine = as_if(model, setup, studies)
                shares = sorted(1 - in_time(as_if(d, setup, studies), LIMIT, files) for d in drawn)
                out = int(len(shares) * (1 - shards.SURE) / 2)
                cells += [f"{slowest(mine, files, 0.9):,.0f}", f"{1 - in_time(mine, LIMIT, files):.1%}", f"{shares[out]:.1%} to {shares[-1 - out]:.1%}"]
                if studies == STUDIES:
                    cells.append(f"{1 - in_time(mine[1:], LIMIT, files):.1%}")
            print("\t".join(cells))
    return 0


def show_group() -> int:
    runs, seen = records()
    with (RECORDED / "members.tsv").open(encoding="utf-8", newline="") as f:
        listed = list(csv.DictReader(f, delimiter="\t"))
    print("landing\tbegan\tchanges\tits run\tthe changes' last runs\ttheir earlier runs\ttogether\tif the landing's run is charged to each change")
    for x in with_jobs(seen, STUDIES):
        mine = {r["pull"]: r["commits"].split() for r in listed if r["landing"] == x.run.run}
        if len(mine) < 2:
            continue
        b = tail.bill(x, mine, runs)
        once = sum(b.group.values())
        print(f"{x.run.run}\t{clock(x.run.created)}\t{' '.join(f'#{p}' for p in mine)}\t{once:,}\t{sum(b.last.values()):,} ({len(b.last)})\t{sum(b.earlier.values()):,} ({len(b.earlier)})\t{b.total:,}\t{b.total + once * (len(mine) - 1):,}")
    return 0


# --- Small made-up runs -----------------------------------------------------------------------------------------------------------------

def rules() -> int:
    ok = "success"

    def run(name: str, *studies: int, roots: tuple[int, int] = (50, 60), last: str = ok) -> Run:
        results = [*[ok] * (len(studies) - 1), last]
        made = [*(Job(f"agda (studies{i + 1})", 1, 10, 20, 20 + s, r) for i, (s, r) in enumerate(zip(studies, results))),
                *(Job(f"agda-roots ({i + 1})", 1, 10, 25, 25 + s, ok) for i, s in enumerate(roots))]
        verdict = Job("agda-verdict", 1, 25 + max(roots), 27 + max(roots), 29 + max(roots), ok)
        after = max(j.ended or 0 for j in (*made, verdict))
        return Run(name, "CI", "change", 0, True, (Job("changes", 1, 0, 5, 10, ok), *made, verdict, Job(ends.VERDICT, 1, after, after + 1, after + 5, ok)))

    def seen(r: Run, files: int = 100) -> Seen:
        return Seen(r, files, {}, (), ())
    a, b, killed, off = run("1", 100, 300), run("2", 400, 200, 300), run("3", 900, 1801, last="cancelled"), run("4", 100, 40, last="failure")
    grid = [seen(run(str(i), 100 + i, 200 + i, 300 + i, roots=(150, 160)), 100 + i) for i in range(20)]
    model = pools([kinds(x) for x in grid], 3)
    mixed = pools([redealt(([Point(200, 120)] * 2, [Point(200, 9)]), 0, 3), ([Point(100, 40)] * 3, [Point(100, 9)])], 3)
    return ends.report([
        ("records: joined in order", [r.run for r in joined([([a], [seen(a)]), ([b], [])])[0]] == ["1", "2"]),
        ("records: a run in two of them", ends.refuses(lambda: joined([([a], []), ([b, a], [])]))),
        ("runs by their number of study jobs, without failed ones", [x.run.run for x in with_jobs(map(seen, (a, b, killed, off)), 2)] == ["1", "3"]),
        ("a run's jobs by kind", kinds(seen(b, 7)) == ([Point(7, 400), Point(7, 200), Point(7, 300)], [Point(7, 50), Point(7, 60)])),
        ("redealt: the setup stays, the work is shared", redealt(([Point(9, 100), Point(9, 260)], [Point(9, 70)]), 60, 4) == ([Point(9, 80), Point(9, 160)], [Point(9, 70)])),
        ("redealt to as many: nothing changes", redealt(kinds(seen(b)), 60, 3) == kinds(seen(b))),
        ("the longest job may be one of the roots", (any_longest(b), any_longest(run("5", 90, 80, roots=(70, 95)))) == (known(400), known(95))),
        ("the longest job: stopped at the limit", any_longest(killed) == longest(killed)),
        ("the estimate against the runs it is made from: none above all", above(grid, model, any_longest, 1) == 0),
        ("the estimate against slower runs: all above", above([seen(run(str(i), 900, 900, 900), 100 + i) for i in range(5)], model, longest, 0.9) == 5),
        ("one number of study jobs: CAF18's pools", model == (pool([tail.of_kind(x, "study") for x in grid]), pool([tail.of_kind(x, "agda-roots") for x in grid]))),
        ("other numbers of study jobs, redealt: each job counts once", (mixed[0].each, mixed[0].off) == (3, (1.0,) * 5) and mixed[0].line(300) == 120),
        ("more study jobs, the same roots", (as_if(model, 10, 6)[0].each, as_if(model, 10, 6)[1]) == (6, model[1])),
        ("more study jobs: the estimate is that of redealt runs", abs(as_if(model, 10, 6)[0].line(110) - pools([redealt(kinds(x), 10, 6) for x in grid], 6)[0].line(110)) < 1e-9),
    ])


# --- What collect.sh fetched ----------------------------------------------------------------------------------------------------------------

def members_of(x: Seen, recorded: set[str]) -> list[str]:
    """Of each change of a landing: its number and its commits that have a run in the records, the one that landed first."""
    found = list[str]()
    for line in shards.git("log", "--first-parent", "--merges", "--format=%P %s", f"-{len(x.members) + 1}", x.run.head).splitlines():
        m = re.match(r"(\w{40}) (\w{40}) Merge pull request #(\d+) ", line)
        if m and m[2] in x.members:
            commits = [c for c in shards.git("rev-list", "--first-parent", m[2], f"^{m[1]}").split() if c == m[2] or c in recorded]
            found.append(f"{x.run.run}\t{m[3]}\t{' '.join(commits)}")
    need(len(found) == len(x.members), f"landing {x.run.run}: {len(found)} of {len(x.members)} changes found")
    return found


def read(place: Path) -> int:
    with patch.object(shards, "RECORDED", RECORDED):
        shards.read(place)
    runs, seen = records()
    recorded = {r.head for r in runs}
    lines = [line for x in with_jobs(seen, STUDIES) if x.run.source == "landing" and len(x.members) > 1 for line in members_of(x, recorded)]
    (RECORDED / "members.tsv").write_text("\n".join(["landing\tpull\tcommits", *lines]) + "\n", encoding="utf-8")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "times": show_times, "room": show_room, "group": show_group}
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
