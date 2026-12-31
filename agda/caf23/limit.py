#!/usr/bin/env python3
"""The next limit of the Agda check in CI (step CAF23; doc/reports/REPORT-CAF23.md).

    limit.py rules          the analysis on small made-up cases with known answers
    limit.py runs           the runs with eleven study jobs since CAF22, successful and failed, and what reaches a trigger
    limit.py growth         what CA19F checks since PR 1563, and the directories that check the moved proofs
    limit.py divide         the work of each share of the roots, by today's division and by others: a calculation
    limit.py jobs           the study jobs with proofs moved, now and after later rounds, with eleven jobs and more: a replay
    limit.py room           runs that start together, on as many machines as GitHub gives: a simulation
    limit.py measured       the runs on this machine, each copy twice and in both orders
    limit.py cost FILE      writes a new caf3/cost.tsv from CAF22's times of all modules
    limit.py read DIR       makes recorded/{runs,jobs,shards}.tsv from what caf17/collect.sh put into DIR

The copies: `unchanged`; `two` and `seven` with so many closed proofs moved (patch.py); `newer times`, whose only change is caf3/cost.tsv.
Nothing here asks GitHub, runs Agda or changes a file outside recorded/, but for FILE. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import heapq
import io
import re
import statistics
import string
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Final
from unittest.mock import patch as replaced

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(AGDA / step) for step in ("caf3", "caf14", "caf16", "caf17", "caf18", "caf19", "caf20", "caf21", "caf22")]
import eleven  # noqa: E402
import ends  # noqa: E402
import gate  # noqa: E402
import margin  # noqa: E402
import observe as nine  # noqa: E402
import patch  # noqa: E402
import shards  # noqa: E402
import shares  # noqa: E402
import split  # noqa: E402
from ends import NoVerdict, clock, need  # noqa: E402
from share import Luck, clocks, lasts  # noqa: E402
from shards import Seen, first  # noqa: E402
from split import Group  # noqa: E402

RECORDED: Final = HERE / "recorded"
BASE: Final = "001d878051e87f7514eb0b44309bd2989dde4260"
AMOUNTS: Final = "23a7dda6322ed46e2e0fea1ccf7963ad2a0805ce"      # the change of CA19F, PR 1563
FILES: Final = 3400
SLOW: Final = 1600
MACHINES: Final = 40         # GitHub never ran more of our jobs at once in these hours
SHORT: Final = ("modules", "clients", "generator", "collision", "routes")
LAST: Final = 35             # the last round of directories in the base
COPIES: Final = ("unchanged", "two", "seven", "newer times")
SHARES: Final = re.compile(r"^SHARES: Final = \((.*?)\)", re.M)
Cost = Mapping[str, int]        # hundredths of a second, as in caf3/shares.py


def rows(name: str) -> list[dict[str, str]]:
    with (RECORDED / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


# --- The runs -----------------------------------------------------------------------------------------------------------------------------

def observed() -> list[Seen]:
    """CAF22's runs with eleven study jobs and those after them. A run in two records is refused."""
    _, seen = margin.records((*eleven.FOLDERS, RECORDED))
    return [x for x in seen if x.run.studies == eleven.STUDIES]


def roots_of(x: Seen) -> tuple[int, ...]:
    """Two shares, or as many as the tested tree had."""
    return tuple(j.seconds for j in sorted((j for j in first(x.run).jobs if j.name.startswith("agda-roots")), key=lambda j: j.name))


def reached(files: int, seconds: Mapping[str, int]) -> list[str]:
    """What is at a trigger, or over it."""
    return [f"{files:,} files"] * (files >= FILES) + [f"{job} {s:,} s" for job, s in seconds.items() if s >= SLOW]


def division_of(x: Seen) -> str:
    """By what the tested tree divides its roots: how many shares, and the times of cost.tsv."""
    def text(path: str) -> str:
        return gate.git(AGDA.parent, "show", f"{x.run.head}:agda/caf3/{path}")
    found = SHARES.search(text("shares.py"))
    need(found is not None, "no line SHARES")
    assert found is not None
    return f"{len(found[1].split(','))} shares, times of {text('cost.tsv').count(chr(10)) - 1:,} modules"


def show_runs() -> int:
    every = observed()
    mine = {r["run"] for r in rows("runs.tsv")}
    late = [x for x in every if x.run.run in mine]
    good = [x for x in every if ends.unfit(first(x.run)) is None]
    print(f"{len(late)} runs since CAF22's nine, {clock(late[0].run.created)} to {clock(late[-1].run.created)} UTC: " + ", ".join(f"{n} {w}" for w, n in sorted(Counter(ends.unfit(first(x.run)) or "used" for x in late).items()))
          + f"; started again: {sum(x.run.attempts > 1 for x in late)}")
    print("not successful: " + ("; ".join(f"{x.run.run} {j.name} {j.result} after {j.seconds:,} s" for x in late for j in x.run.jobs if j.kind.startswith("agda") and j.result != "success") or "none"))
    print("\nfiles\truns\tlongest study job, median\tmost\troots 1, median\tmost\troots 2, median\tmost\tlonger share, median\truns decided by a share")
    for low, high in ((0, 3170), (3170, 3220), (3220, 3270), (3270, 3291), (3291, 9999)):
        xs = [x for x in good if low <= x.size < high]
        study, both = [max(eleven.study_jobs(x).values()) for x in xs], [roots_of(x) for x in xs]
        print(f"{min(x.size for x in xs):,} to {max(x.size for x in xs):,}\t{len(xs)}\t" + "\t".join(f"{statistics.median(v):,.0f}\t{max(v):,}" for v in (study, *zip(*both))) + f"\t{statistics.median(map(max, both)):,.0f}\t{sum(max(r) > s for r, s in zip(both, study))}")
    print("\nfrom 3,275 files on, by the division of the tested tree\tfiles\truns\tlonger share, median\tmost\tlonger by, median\tmost")
    kinds: dict[str, list[Seen]] = {}
    for x in good:
        if x.size >= 3275:
            kinds.setdefault(division_of(x), []).append(x)
    for kind, xs in kinds.items():
        both = [roots_of(x) for x in xs]
        apart = [max(r) / min(r) - 1 for r in both]
        print(f"{kind}\t{min(x.size for x in xs):,} to {max(x.size for x in xs):,}\t{len(xs)}\t{statistics.median(map(max, both)):,.0f}\t{max(map(max, both)):,}\t{statistics.median(apart):.0%}\t{max(apart):.0%}")
    print("\nrun\tsort\tfiles\tlongest study job\tseconds\tits sources\troots 1\troots 2")
    for x in good[-10:]:
        jobs = eleven.study_jobs(x)
        name = max(jobs, key=lambda n: jobs[n])
        print("\t".join([x.run.run, x.run.source, f"{x.size:,}", name[6:-1], f"{jobs[name]:,}", str(x.shards[name].sources), *(f"{r:,}" for r in roots_of(x))]))
    print("\nat a trigger: " + ("; ".join(f"{x.run.run} {w}" for x in every for w in reached(0 if ends.unfit(first(x.run)) else x.size, {j.name: j.seconds for j in x.run.jobs if j.kind.startswith("agda")})) or "none") + ". A job counts also where another one of its run failed")
    top = [(max(v), x) for x in good for v in [roots_of(x)]]
    most, where = max(top, key=lambda t: t[0])
    print(f"longest share of the roots in a run that passed: {most:,} s in {where.run.run}, {shards.LIMIT - most} below the limit; files: {max(x.size for x in good):,} at the most, and the trigger is {FILES:,}")
    return 0


# --- The study's text -----------------------------------------------------------------------------------------------------------------------

def show_growth() -> int:
    was, now, last = (eleven.checked_by(r) for r in (AMOUNTS + "^", AMOUNTS, BASE))
    g = Group("CA19F")
    print(f"CA19F checks {len(was[g])} modules of the study before PR 1563 and {len(now[g])} after")
    more = now[g] - was[g]
    known = {m.name: m.seconds for m in eleven.modules()}
    print(f"more: {len(more)}, in {len({m.split('.')[0] for m in more})} directories; {sum(known.get(m, 0) for m in more):.0f} s of the {sum(m in known for m in more)} that CAF22 timed")
    print(f"other directories that import the new modules of CA19F: {sum('CA19F.GivenAmount' in ms and d != g for d, ms in last.items())}")
    before = eleven.checked_by(eleven.BASE)
    print(f"\ndirectories that check it\tat CAF22's base, of {len(before)}\ttoday, of {len(last)}")
    for m in eleven.MOVED:
        print(f"{m}\t{sum(m in ms for ms in before.values())}\t{sum(m in ms for ms in last.values())}")
    return 0


def newer(names: frozenset[str]) -> dict[str, int]:
    """CAF22's times of the modules that are still there."""
    return {m.name: round(100 * m.seconds) for m in eleven.modules() if m.name in names}


def moved(times: Cost, proofs: Cost) -> dict[str, int]:
    """The times when each of these proofs has left its `Controls` for `All`. The two were timed apart, so a proof may seem to take longer
    than its module. Then it is all of the module."""
    out = dict(times)
    for m, proof in proofs.items():
        t = min(proof, times[m])
        out[m] -= t
        out[f"{m.split('.')[0]}.All"] = t
    return out


@dataclass(frozen=True)
class Division:
    seconds: tuple[float, ...]      # of the modules that each share checks
    twice: float                    # of those that more than one share checks


def weigh(parts: Sequence[set[str]], work: Cost) -> Division:
    count = Counter(m for p in parts for m in p)
    return Division(tuple(sum(work[m] for m in p) / 100 for p in parts), sum(work[m] for m, n in count.items() if n > 1) / 100)


@contextmanager
def copy(steps: Sequence[str]) -> Iterator[Path]:
    """agda/ of the base in a directory that is gone afterwards, with these proofs moved."""
    with tempfile.TemporaryDirectory(prefix="caf23-") as d:
        packed = subprocess.run(["git", "archive", BASE, "agda", "doc/trace"], cwd=AGDA.parent, capture_output=True, check=True).stdout
        with tarfile.open(fileobj=io.BytesIO(packed)) as t:
            t.extractall(d, filter="data")
        if steps:
            patch.apply(Path(d), steps)
        yield Path(d) / "agda"


def texts_of(agda: Path) -> dict[str, str]:
    """All modules, as caf3/shares.py reads them for the balance."""
    return {p.relative_to(agda / top).with_suffix("").as_posix().replace("/", "."): p.read_text(encoding="utf-8") for top in ("src", "clients") for p in sorted((agda / top).rglob("*.agda"))}


def divided(agda: Path, cost: Cost, jobs: int) -> list[set[str]]:
    """What the roots of each share reach, by the landed `shares.divide`."""
    inventory, _ = gate.read_inventory(gate.tsv_files(agda / gate.INVENTORY))
    with replaced.object(shares, "SHARES", tuple(range(1, jobs + 1))):
        found = shares.divide(agda, [e.path for e in inventory.values() if e.kind in gate.ROOTS], cost)
    texts = texts_of(agda)
    return [shares.below(texts, [r.split("/", 1)[1].removesuffix(".agda").replace("/", ".") for r in s]) for s in found]


def proofs_of(steps: Sequence[str]) -> dict[str, int]:
    return {r["module"]: round(100 * float(r["seconds"])) for r in eleven.rows("definitions.tsv") if r["module"] in eleven.MOVED and r["module"].split(".")[0] in steps}


MOVES: Final[Mapping[str, tuple[str, ...]]] = {"unchanged": (), "two": patch.LARGEST, "seven": patch.STEPS}


def show_divide() -> int:
    print("seconds of the modules' own time, once each, by CAF22's times; a module without one counts by its length\nproofs moved\tdivided by the times of\tjobs\tseconds of each share\tlongest\tchecked in more than one share")
    for name, steps in MOVES.items():
        with copy(steps) as agda:
            texts, old = texts_of(agda), shares.read_cost(agda / shares.COST)
            new = newer(frozenset(texts))
            if name == "unchanged":
                print(f"({len(texts):,} modules; {sum(m in old for m in texts)} have a time of 26 December in caf3/cost.tsv, {len(new):,} one of CAF22)")
            now = moved(new, proofs_of(steps))
            work = shares.work_of(texts, now)
            for whose, cost in (("26 December", old), ("CAF22", now)):
                for jobs in (2, 3):
                    d = weigh(divided(agda, cost, jobs), work)
                    print(f"{name}\t{whose}\t{jobs}\t{' '.join(f'{x:,.0f}' for x in d.seconds)}\t{max(d.seconds):,.0f}\t{d.twice:,.0f}")
    return 0


def write_cost(file: Path) -> int:
    """The new cost.tsv. The times are those of the audited modules at CAF22's base."""
    names = frozenset(p.relative_to(AGDA / top).with_suffix("").as_posix().replace("/", ".") for top in ("src", "clients") for p in (AGDA / top).rglob("*.agda"))
    lines = [f"{m}\t{t / 100:.2f}" for m, t in sorted(newer(names).items())]
    file.write_text("\n".join([f"# Seconds that Agda needed for each module of the audit at {eleven.BASE[:8]}, without what it imports: one run of each share, for the balance alone", *lines]) + "\n", encoding="utf-8")
    print(f"{len(lines)} modules")
    return 0


# --- The study jobs ---------------------------------------------------------------------------------------------------------------------------

def rounds(last: int, count: int) -> list[Group]:
    """The directories that so many later rounds add, twenty each and named as the rounds before did."""
    return [Group(f"CA{last + 1 + n}{letter}") for n in range(count) for letter in string.ascii_uppercase[:20]]


def show_jobs() -> int:
    model, uses = eleven.model(), eleven.checked_by(BASE)
    factor = 0.83 * 0.902       # CAF22: seconds saved for each of the profile's; CAF21: local seconds on the even machine
    good = [x for x in observed() if ends.unfit(first(x.run)) is None]
    luck = Luck(tuple(sorted(s.sources for x in good for s in x.shards.values())), model.errors, 30, model.rest)
    print(f"{len(uses)} directories, {sum(g not in model.seconds for g in uses)} of them never timed: they count as the mean of the round before, and so do those of later rounds")
    print(f"rounds after this base\tstudy jobs\tproofs moved\tlongest study job, median\tnine tenths\tat {SLOW:,} s or more\teven seconds of each job")
    for later in (0, 1, 2):
        groups = [*uses, *rounds(LAST, later)]
        for jobs in (eleven.STUDIES, 13, 14):
            for name, steps in MOVES.items():
                less = eleven.saved(uses, {m: t / 100 for m, t in proofs_of(steps).items()})
                times = {g: model.seconds.get(g, model.new) - factor * less.get(g, 0) for g in groups}
                c = clocks(split.deal(groups, jobs), times, jobs)
                print(f"{later}\t{jobs}\t{name}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, SLOW):.1%}\t{' '.join(f'{x:.0f}' for x in c)}")
    return 0


def ends_of(jobs: Sequence[float], runs: int, machines: int) -> list[float]:
    """When the last job of each run ends, if so many equal runs start together. The jobs wait in line, one run after the other."""
    free = [0.0] * machines
    last = []
    for _ in range(runs):
        end = 0.0
        for seconds in jobs:
            begin = heapq.heappop(free)
            heapq.heappush(free, begin + seconds)
            end = max(end, begin + seconds)
        last.append(end)
    return last


def show_room() -> int:
    """How long runs last that start together, with the medians of what isn't calculated."""
    model, uses = eleven.model(), eleven.checked_by(BASE)
    groups = [*uses, *rounds(LAST, 1)]
    times = {g: model.seconds.get(g, model.new) for g in groups}
    good = [x for x in observed() if ends.unfit(first(x.run)) is None]
    sources = statistics.median(s.sources for x in good for s in x.shards.values())
    short = [statistics.median(j.seconds for x in good for j in first(x.run).jobs if j.name == f"agda ({part})") for part in SHORT]
    # Of the roots: the pull of a round is left out, and the seconds are those of the base on the machine of CAF22's times.
    with copy(()) as agda:
        texts = texts_of(agda)
        cost = newer(frozenset(texts))
        work = shares.work_of(texts, cost)
        roots = {n: weigh(divided(agda, cost, n), work).seconds for n in (2, 3)}
    print(f"minutes until the last long job of each run ends, one round after the base; {MACHINES} machines, one with {sources:.0f} s for the sources\nstudy jobs\tshares of the roots\tlong jobs of a run\tone run\ttwo together\ttwo beside six other jobs\tthree together")
    for studies, parts in ((eleven.STUDIES, 2), (eleven.STUDIES, 3), (14, 3)):
        jobs = [*short, *(lasts(c, 30, sources, model.rest) for c in clocks(split.deal(groups, studies), times, studies)), *roots[parts]]
        cells = [ends_of(jobs, runs, MACHINES - busy) for runs, busy in ((1, 0), (2, 0), (2, 6), (3, 0))]
        print(f"{studies}\t{parts}\t{len(jobs)}\t" + "\t".join(" ".join(f"{x / 60:.0f}" for x in c) for c in cells))
    return 0


# --- Measured here --------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Both:
    """The seconds of one thing in the first round and in the second, which ran in the other order."""
    one: float
    two: float

    @property
    def mean(self) -> float:
        return (self.one + self.two) / 2

    @property
    def noise(self) -> float:
        """How far the two rounds are apart, of their mean."""
        return abs(self.one - self.two) / self.mean


def pairs(lines: Sequence[Mapping[str, str]], keys: Sequence[str]) -> dict[tuple[str, ...], Both]:
    found: dict[tuple[str, ...], list[float]] = {}
    for r in lines:
        need(r["code"] == "0", f"not successful: {dict(r)}")
        found.setdefault(tuple(r[k] for k in keys), []).append(float(r["seconds"]))
    need(all(len(v) == 2 for v in found.values()), "not everything ran twice")
    return {k: Both(*v) for k, v in found.items()}


def show_measured() -> int:
    print("seconds of `shares.py collect` here, both shares of a copy side by side. A series runs forwards and then backwards, so that each copy has the same mean place in time")
    for series in ("1", "2"):
        found = pairs([r for r in rows("roots.tsv") if r["series"] == series], ("copy", "share"))
        longer = {c: max(found[c, s].mean for s in ("1", "2")) for c in COPIES if (c, "1") in found}
        print(f"\nseries {series}\tshare 1, first\tsecond\tshare 2, first\tsecond\tlonger one, mean\tagainst unchanged\tboth added, mean\tagainst unchanged")
        added = {c: found[c, "1"].mean + found[c, "2"].mean for c in longer}
        for c, t in longer.items():
            print(f"{c}\t" + "\t".join(f"{v:,.0f}" for s in ("1", "2") for v in (found[c, s].one, found[c, s].two)) + f"\t{t:,.0f}\t{t / longer['unchanged'] - 1:+.1%}\t{added[c]:,.0f}\t{added[c] / added['unchanged'] - 1:+.1%}")
        print(f"the same share of the same copy, twice: {max(b.noise for b in found.values()):.1%} apart at the most, {statistics.median(b.noise for b in found.values()):.1%} in the median")
    part = eleven.PART[6:-1]
    whole = pairs(rows("study.tsv"), ("copy", "what"))
    print(f"\nthe job {part}, seconds from the first directory to the last\ncopy\tfirst round\tsecond\tmean\tagainst unchanged\tdirectories that import a moved proof, added\tthe others, added\tagainst unchanged, with the others alike")
    base = whole["unchanged", "whole"].mean
    others = whole["unchanged", "others"].mean
    for c in COPIES[:3]:
        w, m, o = (whole[c, k] for k in ("whole", "moved", "others"))
        print(f"{c}\t{w.one:,.0f}\t{w.two:,.0f}\t{w.mean:,.0f}\t{w.mean / base - 1:+.1%}\t{m.mean:,.0f}\t{o.mean:,.0f}\t{w.mean / base / (o.mean / others) - 1:+.1%}")
    return 0


# --- Small made-up cases --------------------------------------------------------------------------------------------------------------------------

def rules() -> int:
    ran = [{"copy": "x", "share": "1", "code": "0", "seconds": "90"}, {"copy": "x", "share": "1", "code": "0", "seconds": "110"}]
    parts = [{"A", "B"}, {"B", "C"}, {"B"}]
    text = "a\nb\nc\n"
    here = Path("here")

    def stops(act: Callable[[], object]) -> bool:
        try:
            act()
        except SystemExit:
            return True
        return False
    return ends.report([
        ("a trigger: at it, not below it, for any job", reached(3400, {"s": 1599, "r": 1600}) == ["3,400 files", "r 1,600 s"] and reached(3399, {"s": 1}) == []),
        ("a moved proof takes its time along", moved({"P.Controls": 10, "Q": 3}, {"P.Controls": 8}) == {"P.Controls": 2, "P.All": 8, "Q": 3}),
        ("a proof that seems longer than its module is all of it", moved({"P.Controls": 10}, {"P.Controls": 11}) == {"P.Controls": 0, "P.All": 10}),
        ("a share's work, and what is checked twice or more, each counted once", weigh(parts, {"A": 100, "B": 200, "C": 400}) == Division((3, 6, 2), 2)),
        ("two rounds: their mean and how far they are apart", pairs(ran, ("copy", "share")) == {("x", "1"): Both(90, 110)} and (Both(90, 110).mean, Both(90, 110).noise) == (100, 0.2)),
        ("later rounds have twenty new directories each", len(set(rounds(35, 2))) == 40 and rounds(35, 2)[::39] == ["CA36A", "CA37T"]),
        ("two runs on two machines: the second one waits for the first machine that is free", ends_of([4, 1], 2, 2) == [4, 5] and ends_of([4, 1], 2, 9) == [4, 4]),
        ("a run that failed isn't timed", ends.refuses(lambda: pairs([ran[0], {**ran[1], "code": "2"}], ("copy", "share")))),
        ("a copy that ran once", ends.refuses(lambda: pairs(ran[:1], ("copy", "share")))),
        ("a new line stands in front of its neighbour", patch.before(text, "b", "a2", here) == "a\na2\nb\nc\n" and patch.before("ab\nb\n", "b", "x", here) == "ab\nx\nb\n"),
        ("no neighbour, or two: nothing is written", stops(lambda: patch.before(text, "d", "x", here)) and stops(lambda: patch.before(text + "b\n", "b", "x", here))),
        ("a proof that isn't one of the seven", stops(lambda: patch.apply(here, ["CA00A"]))),
        ("the two largest are among the seven", set(patch.LARGEST) <= set(patch.STEPS) and len(patch.STEPS) == 7),
    ])


def read(place: Path) -> int:
    with replaced.object(shards, "RECORDED", RECORDED):
        return shards.read(place) or 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "runs": show_runs, "growth": show_growth, "divide": show_divide, "jobs": show_jobs, "room": show_room, "measured": show_measured}
    for c in commands:
        sub.add_parser(c)
    for c in ("read", "cost"):
        sub.add_parser(c).add_argument("one", type=Path)
    args = ap.parse_args()
    try:
        return read(args.one) if args.command == "read" else write_cost(args.one) if args.command == "cost" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
