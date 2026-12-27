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
    """Seconds. A job that was stopped at the limit would have taken at least so long: `open`."""
    seconds: float
    open: bool = False


def stopped(job: Job) -> bool:
    """At the limit, whatever GitHub calls it. A job that somebody cancelled ends sooner."""
    return job.result in ("cancelled", "timed_out", "failure") and job.started is not None and job.ended is not None and job.seconds >= LIMIT - SLACK


def longest(run: Run) -> Time | None:
    """The longest study job, or None if one of them says nothing: it failed, was cancelled or has no end."""
    mine = [j for j in run.jobs if j.study and not j.copied]
    if any(stopped(j) for j in mine):
        return Time(LIMIT, True)
    if not mine or any(j.result != "success" or j.started is None or j.ended is None for j in mine):
        return None
    return Time(max(j.seconds for j in mine))


def even(jobs: Mapping[str, int], shards: Mapping[str, Shard], sources: float) -> float:
    """The longest study job if each had run on a machine that needs so many seconds for the sources."""
    return max(shards[n].tools + (s - shards[n].tools) * sources / shards[n].sources for n, s in jobs.items())


def parted(shards: Iterable[Shard]) -> list[str]:
    """The groups that more than one study job of a run took."""
    count = Counter(g for s in shards for g in s.groups)
    return sorted(g for g, n in count.items() if n > 1)


# --- Samples ------------------------------------------------------------------------------------------------------------------

def quantile(times: Sequence[Time], q: float) -> Time:
    """The smallest value that at least the share q doesn't exceed. An open one stands behind all ends of its length."""
    need(bool(times), "no sample")
    ordered = sorted(times, key=lambda t: (t.seconds, t.open))
    return ordered[max(0, math.ceil(q * len(ordered) - 1e-9) - 1)]


def at_most(k: int, n: int, q: float) -> float:
    """That at most k of n draws lie below the true quantile q."""
    return sum(math.comb(n, i) * q**i * (1 - q) ** (n - i) for i in range(k + 1))


def limits(times: Sequence[Time], q: float, sure: float = SURE) -> tuple[Time | None, Time | None]:
    """Two of the sample's values between which the true quantile lies with this certainty, whatever the distribution, if the
    runs are independent. None: the sample is too small to give a limit on that side."""
    n, miss = len(times), (1 - sure) / 2
    ordered = sorted(times, key=lambda t: (t.seconds, t.open))
    low = max((k for k in range(1, n + 1) if at_most(k - 1, n, q) <= miss), default=0)
    high = min((k for k in range(1, n + 1) if 1 - at_most(k - 1, n, q) <= miss), default=n + 1)
    return ordered[low - 1] if low else None, ordered[high - 1] if high <= n else None


def difference(old: Sequence[float], new: Sequence[float], q: float, sure: float = SURE) -> tuple[float, float, float]:
    """New minus old at the quantile, and the limits by drawing both samples again (4,000 times, a fixed seed)."""
    def at(xs: Sequence[float]) -> float:
        return quantile([Time(x) for x in xs], q).seconds
    rng = random.Random(17)
    drawn = sorted(at(rng.choices(new, k=len(new))) - at(rng.choices(old, k=len(old))) for _ in range(DRAWS))
    cut = int(DRAWS * (1 - sure) / 2)
    return at(new) - at(old), drawn[cut], drawn[-1 - cut]


# --- Landings of several changes -------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Seen:
    """A run with study jobs, and what its commits say."""
    run: Run
    shards: Mapping[str, Shard]
    changed: tuple[str, ...]        # the study directories that differ from the base
    members: tuple[str, ...]        # of a landing of several changes: their heads

    @property
    def files(self) -> int:
        return sum(s.files for s in self.shards.values())

    @property
    def agda_seconds(self) -> int:
        return sum(j.seconds for j in ends.used(self.run) if j.kind.startswith("agda"))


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
            seen.append(Seen(run, shards[run.run], names(r["changed"]), names(r["members"])))
    return runs, seen


def usable(seen: Iterable[Seen]) -> list[Seen]:
    return [x for x in seen if unfit(x.run) is None]


def show_time(t: Time | None) -> str:
    return "unknown" if t is None else f"{'more than ' if t.open else ''}{t.seconds:,.0f}"


def show_runs() -> int:
    runs, seen = records()
    print(f"{len(runs)} CI runs from {clock(runs[0].created)} to {clock(runs[-1].created)} UTC, {len(seen)} with study jobs")
    for k in sorted({x.run.studies for x in seen}):
        mine = [x for x in seen if x.run.studies == k]
        print(f"{k} study jobs: {len(mine)} runs ({', '.join(f'{n} {w}' for w, n in sorted(Counter(unfit(x.run) or 'used' for x in mine).items()))}), {clock(mine[0].run.created)} to {clock(mine[-1].run.created)}, {min(x.files for x in usable(mine))} to {max(x.files for x in usable(mine))} files")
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
    work = [(s.sources, (next(j.seconds for j in x.run.jobs if j.name == n) - s.tools - s.sources) / s.files) for x in good for n, s in x.shards.items()]
    print(f"\n{len(work)} study jobs: correlation of the seconds for the sources with the seconds for each file after them: {statistics.correlation([a for a, _ in work], [b for _, b in work]):.2f}")
    return 0


def typical(seen: Iterable[Seen]) -> float:
    return statistics.median(s.sources for x in seen for s in x.shards.values())


def alike(old: Sequence[Seen], new: Sequence[Seen], within: int = NEAR) -> tuple[list[Seen], list[Seen]]:
    """The runs that have one of the other kind within so many files."""
    return ([x for x in old if any(abs(x.files - y.files) <= within for y in new)], [y for y in new if any(abs(x.files - y.files) <= within for x in old)])


def longest_known(x: Seen) -> float:
    t = longest(x.run)
    need(t is not None and not t.open, f"run {x.run.run}: no longest job")
    assert t is not None
    return t.seconds


def even_of(x: Seen, sources: float) -> float:
    return even({j.name: j.seconds for j in x.run.jobs if j.study}, x.shards, sources)


def few(xs: Sequence[float]) -> str:
    return f"{statistics.median(xs):,.0f} ({len(xs)} runs)" if xs else "no run"


def compare() -> int:
    _, seen = records()
    good = usable(seen)
    sources = typical(good)
    five, six = [[x for x in good if x.run.studies == k] for k in (5, 6)]
    measures: tuple[tuple[str, Callable[[Seen], float]], ...] = (
        ("longest study job", longest_known),
        (f"the same on even machines ({sources:.0f} s for the sources)", lambda x: even_of(x, sources)),
        ("longest wait of an Agda job for a machine", lambda x: max(wait(x.run, j) for j in x.run.jobs if j.kind.startswith("agda"))),
        ("waiting on the deciding path", lambda x: sum(leg.wait for leg in ends.path(x.run))),
        ("whole run, to its verdict", lambda x: whole(x.run)),
        ("machine time of the Agda jobs", lambda x: x.agda_seconds))
    for title, (old, new) in ((f"## Like size: runs that have one of the other kind within {NEAR} files", alike(five, six)), ("## All runs, of any size", (five, six))):
        print(f"{title}\n{len(old)} runs with five jobs, {ends.spread(x.files for x in old)} files; {len(new)} with six, {ends.spread(x.files for x in new)} files")
        print("seconds\tquantile\tfive\tfive, limits\tsix\tsix, limits\tsix minus five\tits limits")
        for name, what in measures:
            for q in (0.5, 0.9):
                a, b = [[Time(what(x)) for x in xs] for xs in (old, new)]
                d, low, high = difference([t.seconds for t in a], [t.seconds for t in b], q)
                cells = [c for ts in (a, b) for c in (show_time(quantile(ts, q)), " to ".join(map(show_time, limits(ts, q))))]
                print("\t".join([name, "median" if q == 0.5 else "nine tenths", *cells, f"{d:+,.0f}", f"{low:+,.0f} to {high:+,.0f}"]))
        print()
    old, new = alike(five, six)
    sorts: Sequence[tuple[str, str, Callable[[Seen], str]]] = (
        ("by the number of study directories that differ from the base", "none, one, two or more", lambda x: ("none", "one", "two or more")[min(2, len(x.changed))]),
        ("by the sort of run", "main, landing, change", lambda x: x.run.source))
    for title, labels, sort in sorts:
        print(f"## Like size, {title}: median of the longest study job, five and six")
        for label in labels.split(", "):
            print("\t".join([label, *(few([longest_known(x) for x in xs if sort(x) == label]) for xs in (old, new))]))
        print()
    print("## How much of the scatter is the machines': the longest study job by the line through the runs of its number of jobs")
    for k, xs in ((5, five), (6, six)):
        for name, what in measures[:2]:
            fit = ends.line([(x.files, what(x)) for x in xs])
            off = sorted(what(x) / fit(x.files) for x in xs)
            print(f"{k} jobs, {name}: {off[0]:.2f} to {off[-1]:.2f}, eight tenths within {off[len(off) // 10]:.2f} to {off[-1 - len(off) // 10]:.2f}; {fit.each:+.2f} s for each file more, {fit(2400):,.0f} s at 2,400 files")
    each = ends.line([(x.files, longest_known(x)) for x in five]).each * 5 / 6
    fit = ends.line([(x.files, longest_known(x)) for x in six])
    worst = max(longest_known(x) / fit(x.files) for x in six)
    print(f"if each file more adds 5/6 of what it added to five jobs ({each:.2f} s), a run as unlucky as the worst with six ({worst:.2f} times the line) reaches the limit at {2400 + (LIMIT / worst - fit(2400)) / each:,.0f} files")
    print("\n## On the deciding path, the last Agda job before a verdict")
    for k, xs in ((5, five), (6, six)):
        last = Counter(PART.sub("", [leg.name for leg in ends.path(x.run) if leg.name.startswith("agda") and leg.name != "agda-verdict"][-1]) for x in xs)
        print(f"{k} jobs: " + ", ".join(f"{n} {w}" for w, n in last.most_common()))
    print("\n## Runs needed")
    for n in range(5, 200):
        if limits([Time(i) for i in range(n)], 0.9)[1] is not None:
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
        return Seen(r, {j.name: shard(files if j.name == "agda (studies1)" else 0, j.name) for j in r.jobs if j.study}, changed, members)
    ok = "success"
    fine, killed = run("1", (900, ok), (1000, ok)), run("2", (900, ok), (1801, "cancelled"))
    broken, called_off = run("3", (900, ok), (40, "failure")), run("4", (900, ok), (400, "cancelled"))
    again = replace(fine, jobs=(*(replace(j, attempt=2, created=5000) for j in fine.jobs), Job("agda (studies2)", 2, 5000, 5010, 5710, ok)))
    many = [i * i / 7 for i in range(300)]
    tens = [Time(10 * i) for i in range(1, 11)]
    cut = [Time(5), Time(7), Time(LIMIT, True), Time(LIMIT, True)]
    a, b = seen(run("5", (100, ok), head="x"), "CA1A"), seen(run("6", (200, ok), head="y"), "CA1B")
    both = seen(run("7", (150, ok), source="landing"), "CA1A", "CA1B", members=("x", "y"))
    machine = {"agda (studies1)": 630, "agda (studies2)": 1230}
    here = {"agda (studies1)": shard(1, "A", sources=200), "agda (studies2)": shard(1, "B", sources=400)}
    return ends.report([
        ("the longest job", longest(fine) == Time(1000)),
        ("a job stopped at the limit: at least so long, not a time", longest(killed) == Time(LIMIT, True)),
        ("a job stopped at the limit: its machine time counts", runner_seconds(killed) == runner_seconds(fine) + 801),
        ("a job that failed at once isn't a short one", longest(broken) is None),
        ("a job that somebody cancelled wasn't stopped at the limit", longest(called_off) is None and not any(map(stopped, called_off.jobs))),
        ("a run without study jobs", longest(replace(fine, jobs=fine.jobs[:1])) is None),
        ("a retry: the copied times aren't those of the new attempt", longest(again) == Time(700)),
        ("a retry: copied jobs cost nothing", runner_seconds(again) == 700),
        ("even machines: the slower machine's job shrinks", even(machine, here, 200) == 630),
        ("even machines: the tools' time stays", even({"agda (studies1)": 630}, here, 100) == 30 + 300),
        ("two jobs of a run with the same group", parted([shard(1, "A", "B"), shard(1, "B", "C")]) == ["B"] and parted(here.values()) == []),
        ("the median and nine tenths", (quantile(tens, 0.5), quantile(tens, 0.9), quantile(tens, 1)) == (Time(50), Time(90), Time(100))),
        ("stopped jobs move the median, but have no end", (quantile(cut, 0.5), quantile(cut, 0.75)) == (Time(7), Time(LIMIT, True))),
        ("no sample", ends.refuses(lambda: quantile([], 0.5))),
        ("limits for the median: the second and the ninth of ten", limits(tens, 0.5) == (Time(20), Time(90))),
        ("limits for the tail: ten runs give no upper one", limits(tens, 0.9) == (Time(70), None)),
        ("limits: five runs give none for the median", limits(tens[:5], 0.5) == (None, None)),
        ("limits: chances add up", abs(at_most(10, 10, 0.3) - 1) < 1e-12 and abs(at_most(0, 3, 0.5) - 0.125) < 1e-12),
        ("the difference of two samples, and nothing drawn if all are equal", difference([5] * 4, [3] * 4, 0.5) == (-2, -2, -2)),
        ("the difference: the same each time", difference(many, many[::2], 0.5) == difference(many, many[::2], 0.5)),
        ("like size: only what has a neighbour", [[x.files for x in xs] for xs in alike([seen(fine, files=10), seen(fine, files=100)], [seen(fine, files=40), seen(fine, files=125)], 25)] == [[100], [125]]),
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


def read(place: Path) -> int:
    runs, jobs, shards, whole_trees = list[str](), list[str](), list[str](), 0
    listed = {x["id"]: x for x in map(json.loads, (place / "runs.jsonl").read_text(encoding="utf-8").splitlines()) if x["name"] == "CI"}
    for run, r in sorted(listed.items()):
        head, branch = text(r["head_sha"]), text(r["head_branch"])
        source = "main" if branch == "main" else "landing" if branch.startswith("claude/batch-") else "change"
        mine = [j for j in map(json.loads, (place / "jobs" / f"{run}.jsonl").read_text(encoding="utf-8").splitlines()) if j["conclusion"] != "skipped"] if r["status"] == "completed" else []
        changed, members = list[str](), list[str]()
        if any(text(j["name"]).startswith("agda (studies") for j in mine) or not mine or max(j["run_attempt"] for j in mine) > 1:
            for j in sorted(mine, key=lambda j: (j["run_attempt"], j["name"])):
                times = [second(text(j[k])) if j[k] else "" for k in ("created_at", "started_at", "completed_at")]
                jobs.append("\t".join(map(str, (run, j["run_attempt"], j["name"], *times, j["conclusion"] or ""))))
        base, files = "", 0
        for j in sorted(mine, key=lambda j: text(j["name"])):
            if not text(j["name"]).startswith("agda (studies") or j["conclusion"] != "success":
                continue
            lines = (place / "logs" / f"{j['id']}.txt").read_text(encoding="utf-8").replace("\ufeff", "").splitlines()
            begun, agda = second(text(j["started_at"])), second(field(lines, r"^(\S+) .*Checking ", "first check")[1])
            first = second(field(lines, r"^(\S+) .*Checking .*/group-", "first group")[1])
            last = field(lines, r": \d+ sources; groups (.*): (\d+) files", "last word")
            files += int(last[2])
            shards.append(f"{run}\t{j['name']}\t{last[2]}\t{agda - begun}\t{first - agda}\t{field(lines, r' Region: (.+)$', 'region')[1]}\t{last[1]}")
            merged = next((m for x in lines if (m := re.search(r"HEAD is now at \w+ Merge (\w{40}) into (\w{40})", x))), None)
            need(merged is None or merged[1] == head, f"{run} tested another head")
            base = merged[2] if merged else base
        if files:
            base = base or git("rev-parse", f"{head}^1").strip()
            fork = git("merge-base", base, head).strip()
            changed = sorted({g for p in git("diff", "--no-renames", "--name-only", fork, head, "--", "agda/clients", "agda/test/refused").splitlines() if (g := study_of(p))})
            if source == "landing":
                members = [p[1] for x in git("log", "--first-parent", "--merges", "--reverse", "--format=%P", f"{base}..{head}").splitlines() if len(p := x.split()) == 2]
            if fork == base:    # then the tree that was tested is the head's
                count = sum(study_of(p) is not None for p in git("ls-tree", "-r", "--name-only", head, "agda/clients", "agda/test/refused").splitlines())
                need(count == files, f"{run}: the study jobs checked {files} files of {count}")
                whole_trees += 1
        runs.append(f"{run}\t{source}\t{second(text(r['created_at']))}\t{r['status']}\t{head}\t{' '.join(changed)}\t{' '.join(members)}")
    RECORDED.mkdir(exist_ok=True)
    for name, top, body in (("runs", "run\tsource\tcreated\tstatus\thead\tchanged\tmembers", runs), ("jobs", "run\tattempt\tjob\tcreated\tstarted\tended\tresult", jobs),
                            ("shards", "run\tjob\tfiles\ttools\tsources\tregion\tgroups", shards)):
        (RECORDED / f"{name}.tsv").write_text("\n".join([top, *body]) + "\n", encoding="utf-8")
    print(f"{len(runs)} runs, {len(jobs)} jobs, {len(shards)} logs; in {whole_trees} runs the study jobs' files add up to those of the tree, by git")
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
