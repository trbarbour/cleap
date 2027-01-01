#!/usr/bin/env python3
"""The Agda check in CI since PR 1632: three shares of the roots, 14 study jobs (step CAF24; doc/reports/REPORT-CAF24.md).

    watch.py rules     the analysis on small made-up runs with known answers
    watch.py runs      each run: waiting, setup, longest jobs, machine time, what ran beside it, and what reaches a trigger
    watch.py replay    the runs against CAF23's replay
    watch.py ahead     the next rounds, by that replay corrected with these runs: a calculation
    watch.py read DIR  makes recorded/{runs,jobs,shards,others}.tsv from what caf17/collect.sh put into DIR. Jobs of
                         earlier runs may lie in DIR/jobs too: a long one may still have held machines

Times are GitHub's own. Nothing here asks GitHub, runs Agda or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import json
import statistics
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final
from unittest.mock import patch as replaced

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(AGDA / step) for step in ("caf3", "caf14", "caf16", "caf17", "caf18", "caf19", "caf20", "caf21", "caf22", "caf23")]
import eleven  # noqa: E402
import ends  # noqa: E402
import limit  # noqa: E402
import margin  # noqa: E402
import shards  # noqa: E402
import split  # noqa: E402
from ends import Job, NoVerdict, Run, clock, need  # noqa: E402
from share import Luck, clocks  # noqa: E402
from shards import Seen, first  # noqa: E402

RECORDED: Final = HERE / "recorded"
STUDIES: Final = 14
SHARES: Final = 3
FILES: Final = 3600
SLOW: Final = 1600
WAITS: Final = 60           # seconds: a longer wait isn't the ordinary start of a machine
BASE: Final = "d9903a84b871aaf2d4d1d959928b16f54725d6b1"        # PR 1632
AFTER: Final = "3a96df949173d7534a39a741414fbe384f462b2f"       # all twenty packages of the round are in
NEWEST: Final = "CA37"
LAST: Final = 37
SAID: Final = {0: "CAF23's base", 1: "one round after it", 2: "two rounds"}


def records() -> tuple[list[Run], list[Seen]]:
    """All CI runs of the time, and those with 14 study jobs and three shares."""
    runs, seen = margin.records((RECORDED,))
    return runs, [x for x in seen if x.run.studies == STUDIES and len(roots_of(x.run)) == SHARES]


def others() -> list[Job]:
    """The jobs of runs without study jobs and of our other workflows, which take machines too."""
    return [Job(r["job"], int(r["attempt"]), int(r["created"]), int(r["started"]), int(r["ended"]), r["result"]) for r in rows("others.tsv")]


def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def roots_of(run: Run) -> dict[str, Job]:
    return {j.name: j for j in run.jobs if j.kind == "agda-roots" and j.attempt == 1}


def agda_of(run: Run) -> list[Job]:
    """The Agda jobs of the first attempt that had a machine."""
    return [j for j in first(run).jobs if j.kind.startswith("agda") and j.started is not None and j.ended is not None]


# --- What ran at once ---------------------------------------------------------------------------------------------------------------------

def most_at_once(jobs: Iterable[Job], begin: int, end: int) -> int:
    """How many of these jobs had a machine at the same moment, between the two times. One that ends at a moment has left by then."""
    changes = sorted((t, d) for j in jobs if j.started is not None and j.ended is not None and j.started < end and j.ended > begin
                     for t, d in ((max(j.started, begin), 1), (min(j.ended, end), -1)))
    most = now = 0
    for _, d in changes:
        now += d
        most = max(most, now)
    return most


def running(jobs: Sequence[Job], run: Run) -> tuple[int, int] | None:
    """How many of these jobs ran while an Agda job of this run had waited for longer than an ordinary start: the least and the most, each
    quarter of a minute of each wait, and not between two waits. None: nothing waited so long."""
    late = [(ends.before(run, j)[0] + WAITS, j.started) for j in agda_of(run) if j.started is not None and ends.wait(run, j) > WAITS]
    counts = [sum(j.started <= t < j.ended for j in jobs if j.started is not None and j.ended is not None)
              for t in sorted({t for a, b in late for t in range(a, b, 15)})]
    return (min(counts), max(counts)) if counts else None


def span(run: Run) -> tuple[int, int]:
    """From the run's start to the end of its last Agda job."""
    return run.created, max(j.ended or 0 for j in agda_of(run))


def beside(run: Run, runs: Sequence[Run]) -> list[Run]:
    """The other runs whose long Agda jobs had a machine while this one's Agda jobs waited or ran."""
    begin, end = span(run)
    return [r for r in runs if r.run != run.run and any(j.started < end and j.ended > begin for j in agda_of(r) if j.study and j.started is not None and j.ended is not None)]


# --- One run ------------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Line:
    files: int
    waited: int             # the longest wait of an Agda job for a machine
    setup: float            # of a study job: the toolchain and the sources, before its first directory; the median of the 14
    study: tuple[str, int]  # the longest one
    roots: tuple[int, ...]
    other: tuple[str, int]  # the longest of the other Agda jobs, which are short as a rule
    agda: float             # machine minutes of the Agda jobs, first attempt
    again: float            # and of what ran again
    verdict: int | None     # seconds until `all green`
    others: int             # other runs with study jobs at the same time
    at_once: int            # jobs of ours that ran at the same moment, at the most
    while_waiting: tuple[int, int] | None


def line(x: Seen, runs: Sequence[Run], more: Sequence[Job]) -> Line:
    run = first(x.run)
    study = max(((j.name, j.seconds) for j in run.jobs if j.study), key=lambda p: p[1])
    every = [j for r in runs for j in ends.used(r)] + [*more]
    again = [j for j in ends.used(x.run) if j.attempt > 1 and j.kind.startswith("agda") and j.ended is not None]
    done = [j.ended for j in run.jobs if j.name == ends.VERDICT and j.ended is not None]
    return Line(x.size, max(ends.wait(run, j) for j in agda_of(run)), statistics.median(s.tools + s.sources for s in x.shards.values()), study,
                tuple(j.seconds for _, j in sorted(roots_of(run).items())),
                max(((j.name, j.seconds) for j in agda_of(run) if not j.study and j.kind == "agda"), key=lambda p: p[1]), sum(j.seconds for j in agda_of(run)) / 60, sum(j.seconds for j in again) / 60,
                done[0] - run.created if done else None, len(beside(run, runs)), most_at_once(every, *span(run)), running(every, run))


def reached(files: int, jobs: Mapping[str, int]) -> list[str]:
    """What is at a trigger, or over it."""
    return [f"{files:,} files"] * (files >= FILES) + [f"{name} {s:,} s" for name, s in jobs.items() if s >= SLOW]


def middle(values: Sequence[float]) -> str:
    """The median and the range; one value stands for itself."""
    return f"{statistics.median(values):,.0f} ({min(values):,.0f} to {max(values):,.0f})" if len(values) > 1 else f"{values[0]:,.0f}" if values else "none"


def usable(seen: Iterable[Seen]) -> list[Seen]:
    return [x for x in seen if ends.unfit(first(x.run)) is None]


def show_runs() -> int:
    (runs, seen), more = records(), others()
    need(bool(seen), "no run")
    good = usable(seen)
    print(f"{len(seen)} runs with {STUDIES} study jobs and {SHARES} shares, {clock(seen[0].run.created)} to {clock(seen[-1].run.created)} UTC: "
          + ", ".join(f"{n} {w}" for w, n in sorted(Counter(ends.unfit(first(x.run)) or "used" for x in seen).items())) + f"; started again: {sum(x.run.attempts > 1 for x in seen)}")
    print("not successful: " + ("; ".join(f"{x.run.run} {j.name} {j.result} after {j.seconds:,} s" for x in seen for j in agda_of(x.run) if j.result != "success") or "none"))
    print("\nrun\tsort\tfiles\tlongest wait\tsetup, median\tlongest study job\tseconds\troots 1\troots 2\troots 3\tlongest other\tseconds\tAgda machine minutes\tagain\tverdict after\tother Agda runs at the time\tjobs of ours at once\tand while one waited")
    lines = [(x, line(x, runs, more)) for x in good]
    for x, n in lines:
        print("\t".join([x.run.run, x.run.source, f"{n.files:,}", str(n.waited), f"{n.setup:.0f}", n.study[0][6:-1], f"{n.study[1]:,}", *(f"{r:,}" for r in n.roots), n.other[0][6:-1], f"{n.other[1]:,}", f"{n.agda:.0f}", f"{n.again:.0f}",
                         f"{n.verdict:,}" if n.verdict is not None else "none", str(n.others), str(n.at_once), "{} to {}".format(*n.while_waiting) if n.while_waiting else ""]))
    print("\nmedian and range\truns\tfiles\tlongest wait\tsetup\tlongest study job\tlongest share\tAgda machine minutes\tverdict after")
    kind: list[tuple[str, Callable[[Line], bool]]] = [
        ("no other Agda run at the time", lambda n: n.others == 0), ("one or two", lambda n: 1 <= n.others <= 2), ("three or four", lambda n: 3 <= n.others <= 4), ("five or six", lambda n: n.others >= 5),
        ("under 3,500 files", lambda n: n.files < 3500), ("3,500 to 3,599", lambda n: 3500 <= n.files < FILES), ("from 3,600 on", lambda n: n.files >= FILES), ("all", lambda n: True)]
    for what, mine in ((what, [n for _, n in lines if of(n)]) for what, of in kind):
        print("\t".join([what, str(len(mine)), *(middle(v) for v in ([n.files for n in mine], [n.waited for n in mine], [n.setup for n in mine], [n.study[1] for n in mine], [max(n.roots) for n in mine],
                                                                     [n.agda for n in mine], [n.verdict for n in mine if n.verdict is not None]))]))
    kinds = Counter(max([("a study job", n.study[1]), ("a share of the roots", max(n.roots)), (n.other[0], n.other[1])], key=lambda p: p[1])[0] for _, n in lines)
    apart = [max(n.roots) / min(n.roots) - 1 for _, n in lines]
    nine = [shards.place([n.study[1] for _, n in lines if (n.files < 3500) == small], 0.9) for small in (True, False)]
    print(f"\nnine tenths of the longest study jobs are at most {nine[0]:,} s under 3,500 files and {nine[1]:,} from there on; the longest share of a run took {statistics.median(apart):.0%} more than the shortest in the median, {max(apart):.0%} at the most")
    print("longest study job: " + ", ".join(f"{name[6:-1]} {k}" for name, k in Counter(n.study[0] for _, n in lines).most_common()))
    print("the longest Agda job was " + ", ".join(f"{k} in {v}" for k, v in sorted(kinds.items())) + f"; a wait of over {WAITS} s in {sum(n.waited > WAITS for _, n in lines)} of {len(lines)} runs")
    print("at a trigger: " + ("; ".join(f"{x.run.run} {w}" for x in seen for w in reached(0 if ends.unfit(first(x.run)) else x.size, {j.name: j.seconds for j in agda_of(x.run)})) or "none") + ". A job counts also where another one of its run failed")
    if good:
        t = [shards.known(max(n.study[1], n.other[1], *n.roots)) for _, n in lines]
        sure = shards.limits(t, 0.5)
        print(f"the longest Agda job of a run: median {statistics.median(x.low for x in t):,.0f}, which with 95% certainty is " + (f"{sure.low:,.0f} to {sure.high:,.0f}" if sure.low > 0 and sure.high < 1e9 else f"not known any closer from {len(t)} runs")
              + f". If none of {len(t)} reached {SLOW:,} s, the share of runs that do is under {1 - 0.05 ** (1 / len(t)):.0%} with the same certainty, if the runs are independent")
    return 0


# --- The replay ----------------------------------------------------------------------------------------------------------------------------------

def show_replay() -> int:
    """CAF23's own calculation for 14 jobs, and CAF22's model on the machines that each run had."""
    _, seen = records()
    good = usable(seen)
    model, uses = eleven.model(), eleven.checked_by(limit.BASE)
    old = [x for x in limit.observed() if ends.unfit(first(x.run)) is None]
    luck = Luck(tuple(sorted(s.sources for x in old for s in x.shards.values())), model.errors, 30, model.rest)
    print("what CAF23 said of the longest of 14 study jobs\tmedian\tnine tenths")
    for later, name in SAID.items():
        groups = [*uses, *limit.rounds(limit.LAST, later)]
        c = clocks(split.deal(groups, STUDIES), {g: model.seconds.get(g, model.new) for g in groups}, STUDIES)
        print(f"{name}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}")
    print("\nrun\tfiles\tlongest study job, seen\tthe same model on this run's machines\tseen over said\tof the run's 14 jobs, median\tleast\tmost")
    whole = []
    for x in good:
        jobs = eleven.study_jobs(x)
        said = {n: model.said(s) for n, s in x.shards.items()}
        each = [jobs[n] / said[n] for n in jobs]
        whole.append(max(jobs.values()) / max(said.values()))
        print(f"{x.run.run}\t{x.size:,}\t{max(jobs.values()):,}\t{max(said.values()):,.0f}\t{whole[-1]:.2f}\t{statistics.median(each):.2f}\t{min(each):.2f}\t{max(each):.2f}")
    print(f"longest study job, seen over said: median {statistics.median(whole):.2f}, {min(whole):.2f} to {max(whole):.2f}")
    return 0


def show_ahead() -> int:
    """The next rounds, by CAF22's model with what these runs showed: their machines, and how far each of their jobs was from the model."""
    _, seen = records()
    good = usable(seen)
    model = eleven.model()
    errors = tuple(sorted(eleven.study_jobs(x)[n] / model.said(s) for x in good for n, s in x.shards.items()))
    luck = Luck(tuple(sorted(s.sources for x in good for s in x.shards.values())), errors, 30, model.rest)
    print(f"{len(errors)} jobs of {len(good)} runs: seen over said, median {statistics.median(errors):.2f}, {errors[0]:.2f} to {errors[-1]:.2f}")
    print(f"tree\tfiles\tstudy jobs\tlongest, median\tnine tenths\truns with {SLOW:,} s or more")
    sizes = [(name, revision, later) for name, revision, later in (("before the round", BASE, 0), ("after it", AFTER, 0), ("one round more", AFTER, 1), ("two", AFTER, 2), ("three", AFTER, 3))]
    size = statistics.fmean(n for g, n in eleven.files_at(AFTER).items() if g.startswith(NEWEST))
    for name, revision, later in sizes:
        count = eleven.files_at(revision)
        groups = [*count, *limit.rounds(LAST, later)]
        more = later * 20 * size
        for jobs in (STUDIES, 17):
            c = clocks(split.deal(groups, jobs), {g: model.seconds.get(g, model.new) for g in groups}, jobs)
            print(f"{name}\t{sum(count.values()) + more:,.0f}\t{jobs}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, SLOW):.1%}")
    small, large = [x for x in good if x.size < 3500], [x for x in good if x.size >= 3600]
    for name, xs in (("seen before the round's last third, under 3,500 files", small), ("seen from 3,600 files on", large)):
        print(f"{name}: {len(xs)} runs, longest study job {middle([max(eleven.study_jobs(x).values()) for x in xs])}")
    return 0


# --- Small made-up runs ---------------------------------------------------------------------------------------------------------------------------

def rules() -> int:
    def job(name: str, start: int, end: int, attempt: int = 1, created: int = 0) -> Job:
        return Job(name, attempt, created, start, end, "success")

    def run(name: str, *jobs: Job, created: int = 0) -> Run:
        return Run(name, "CI", "change", created, True, jobs)
    a = run("a", job("agda (studies1)", 0, 10), job("agda-roots (1)", 5, 20))
    b = run("b", job("agda (studies1)", 10, 30), created=8)
    c = run("c", job("build", 0, 99))
    d = run("d", job("agda (studies1)", 20, 30), created=20)
    return ends.report([
        ("at once: a job that ends when another starts has left", most_at_once([job("x", 0, 5), job("y", 5, 9)], 0, 9) == 1),
        ("at once: two that overlap by a second", most_at_once([job("x", 0, 6), job("y", 5, 9)], 0, 9) == 2),
        ("at once: what ran before or after doesn't count", most_at_once([job("x", 0, 5), job("y", 6, 9)], 5, 6) == 0),
        ("while a job waited: from a minute after it could start until it did", running([job("x", 0, 100), job("y", 70, 80)], run("w", job("agda (studies1)", 90, 99))) == (1, 2)),
        ("what ran between two waits doesn't count",
         running([job("x", 0, 90), job("y", 200, 400)], run("w", job("agda (studies1)", 90, 99), job("agda-roots (1)", 90, 200), job("agda-verdict", 300, 310))) == (1, 1)),
        ("an ordinary start is no wait", running([job("x", 0, 100)], run("w", job("agda (studies1)", WAITS, 99))) is None),
        ("beside: another run's study job while this one's roots still ran", beside(a, [a, b, c]) == [b]),
        ("beside: a run without study jobs doesn't count, nor one that starts when this one ends", beside(a, [a, c, d]) == []),
        ("the first attempt alone has its shares", list(roots_of(run("e", job("agda-roots (1)", 0, 9), job("agda-roots (1)", 20, 29, 2, 19))).values()) == [job("agda-roots (1)", 0, 9)]),
        ("a trigger: at it and not below", reached(FILES, {"s": SLOW - 1, "r": SLOW}) == ["3,600 files", "r 1,600 s"] and reached(FILES - 1, {"s": 1}) == []),
        ("a median with its range", (middle([1, 5, 3]), middle([4]), middle([])) == ("3 (1 to 5)", "4", "none")),
        ("no run is no verdict", ends.refuses(lambda: need(False, "no run"))),
    ])


def read(place: Path) -> int:
    RECORDED.mkdir(exist_ok=True)
    with replaced.object(shards, "RECORDED", RECORDED):
        code = shards.read(place) or 0
    # Every other job that had a machine in this time, of whatever workflow, for a job waits when all of ours together are too many.
    known = {r["run"] for r in rows("jobs.tsv")}
    begin = min(int(r["created"]) for r in rows("runs.tsv"))
    lines = ["run\tattempt\tjob\tcreated\tstarted\tended\tresult"]
    for path in sorted((place / "jobs").glob("*.jsonl")):
        for j in map(json.loads, path.read_text(encoding="utf-8").splitlines()) if path.stem not in known else ():
            if j["conclusion"] != "skipped" and j["started_at"] and j["completed_at"] and ends.second(j["completed_at"]) > begin:
                lines.append("\t".join(map(str, (path.stem, j["run_attempt"], j["name"], *(ends.second(j[k]) for k in ("created_at", "started_at", "completed_at")), j["conclusion"]))))
    (RECORDED / "others.tsv").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return code


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "replay": show_replay, "ahead": show_ahead}
    for c in commands:
        sub.add_parser(c)
    sub.add_parser("read").add_argument("place", type=Path)
    args = ap.parse_args()
    try:
        return read(args.place) if args.command == "read" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
