#!/usr/bin/env python3
"""Step I37: which work decides how long a landing takes, and the most that each repeated stage could save.

    scripts/i37/landing_path.py            the tables of doc/reports/REPORT-I37.md
    scripts/i37/landing_path.py --pr N     one landing's longest chain

It reads the file that `snapshot.py` wrote, and nothing else. Its tests, with a made-up run of known overlap: `test_i37.py`.

The model. A landing's run is a graph of jobs (`NEEDS`, the `needs:` of ci.yml). A job is ready when the last job it needs
has ended; then it waits for a runner; then its segments run one after another. The wait and the segments are as observed, so
the model gives back the observed end of every job (`Run.check`). The longest chain is found from the end of `all green`
backwards: from a job to the job it needed that ended last. A stage's saving is the end of `all green` less its end with that
stage's segments at 0 s, waits kept. It is a bound from above on what reuse could save: a check of the reuse has a cost.
"""
from __future__ import annotations

import argparse
import gzip
import json
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import change_routes  # noqa: E402

DATA: Final = Path(__file__).with_name("landings.json.gz")
NEEDS: Final[Mapping[str, tuple[str, ...]]] = {
    "changes": (), "scripts": (), "build": ("changes",), "agda": ("changes",),
    "audit": ("changes", "build"), "imports": ("changes", "build"), "self-test": ("changes", "build"),
    "all green": ("changes", "build", "audit", "imports", "self-test", "agda", "scripts"),
}
# The modules that every landing of Lean code compiles again, because they read the whole library: the audit's programs and
# jobs, and the three tests of the whole tree.
WHOLE_TREE: Final = re.compile(r"Audit\.|Cleap\.Bridge\.Audit|(audit|coverage|inventory):exe$"
                               r"|Cleap\.Bridge\.(E4Boundary|V18Tests|P15Inventory)$")

WAIT, SETUP, TOOLCHAIN, FETCH = "waiting for a runner", "checkout and job overhead", "installing the toolchain", "fetching the build"
REPLAY, CHANGED, WHOLE = "build step, nothing compiling", "compiling the change", "compiling the audit's modules"
STORE, AUDIT, COVERAGE, IMPORTS = "packing and storing the build", "audit", "coverage", "inventory and import checks"
SELF_TEST, SOURCES, AGDA, GREEN = "self-tests of the checks", "source checks", "Agda study", "final verdict"
CHOOSE, MERGE = "selected to run created", "verdict to merge"
STAGES: Final = (CHOOSE, WAIT, SETUP, TOOLCHAIN, FETCH, REPLAY, CHANGED, WHOLE, STORE, AUDIT, COVERAGE, IMPORTS, SELF_TEST, SOURCES,
                 AGDA, GREEN, MERGE)

STEP_STAGE: Final[Mapping[str, str]] = {
    "Install the toolchain": TOOLCHAIN, "Install Nix": TOOLCHAIN,
    "Look for an early build of this change, beside the ordinary one": FETCH, "Find the store published for the base's tree": FETCH,
    "Download the published store": FETCH, "Unpack the published store": FETCH, "Restore the PR's own Lake store": FETCH,
    "Restore main's Lake store for this base": FETCH, "Report a missing published store": FETCH,
    "Prune the Lake store to this build's live set": STORE, "Pack the store": STORE, "Publish the store for this tree": STORE,
    "Save the Lake store": STORE,
    "Every default target is built": AUDIT, "Audit": AUDIT, "Check the audit's coverage": COVERAGE,
    "Check the module inventory and its import rules": IMPORTS, "Check imports of owned lifts' internal modules": IMPORTS,
    "Check the source semantics' dependencies": IMPORTS,
}


@dataclass(frozen=True)
class Segment:
    stage: str
    seconds: float
    what: str = ""              # a self-test's file


@dataclass(frozen=True)
class Job:
    name: str
    needs: tuple[str, ...]      # names of jobs of the same run
    wait: float                 # from the end of the last needed job to its start
    segments: tuple[Segment, ...]

    @property
    def runs(self) -> float:
        return sum(s.seconds for s in self.segments)


@dataclass(frozen=True)
class Run:
    jobs: Mapping[str, Job]

    def ends(self) -> dict[str, float]:
        """When each job ends, in seconds after the run's creation."""
        done: dict[str, float] = {}
        while len(done) < len(self.jobs):
            ready = [j for n, j in self.jobs.items() if n not in done and all(m in done for m in j.needs)]
            assert ready, "the jobs need each other in a circle"
            for j in ready:
                done[j.name] = max((done[m] for m in j.needs), default=0.0) + j.wait + j.runs
        return done

    def length(self) -> float:
        return self.ends()["all green"]

    def chain(self) -> list[Job]:
        """The longest chain, first job first."""
        ends, at = self.ends(), "all green"
        found = [self.jobs[at]]
        while found[0].needs:
            found.insert(0, self.jobs[max(found[0].needs, key=lambda n: ends[n])])
        # its length is the run's: nothing on it waited for a job outside it
        assert abs(sum(j.wait + j.runs for j in found) - ends[at]) < 1e-6
        return found

    def change(self, f: Callable[[Segment], float]) -> Run:
        """The same run with each segment's time given by `f`."""
        return Run({n: replace(j, segments=tuple(replace(s, seconds=f(s)) for s in j.segments)) for n, j in self.jobs.items()})

    def without(self, *stages: str) -> Run:
        return self.change(lambda s: 0.0 if s.stage in stages else s.seconds)

    def without_waits(self) -> Run:
        return Run({n: replace(j, wait=0.0) for n, j in self.jobs.items()})


def by_stage(jobs: Iterable[Job]) -> dict[str, float]:
    """Seconds by stage, every stage named."""
    total = dict.fromkeys(STAGES, 0.0)
    for job in jobs:
        total[WAIT] += job.wait
        for s in job.segments:
            total[s.stage] += s.seconds
    return total


# ---------------------------------------------------------------------------------------------------------------
# From the recorded data.

def when(stamp: str) -> float:
    """A time of GitHub's or Git's; one without a zone, from a log, is UTC."""
    t = datetime.fromisoformat(stamp)
    return (t if t.tzinfo else t.replace(tzinfo=timezone.utc)).timestamp()


def kind(job: str) -> str:
    """`self-test (part a)` is a `self-test`."""
    return re.sub(r" \(.*\)$", "", job)


@dataclass(frozen=True)
class Overlap:
    """The seconds of [start, end) in which something of a kind was compiled. Bounds on what its removal could save from the
    build step: at least `only` (nothing else was compiled then), at most `some` (the rest of the step stays), if the other
    modules take no longer without it."""
    only: float
    some: float


def overlap(start: float, end: float, chosen: Iterable[tuple[float, float]], others: Iterable[tuple[float, float]]) -> Overlap:
    c, o = list(chosen), list(others)
    cuts = sorted({start, end} | {min(max(t, start), end) for span in c + o for t in span})
    only = some = 0.0
    for a, b in zip(cuts, cuts[1:]):
        inside = [any(x <= a and b <= y for x, y in spans) for spans in (c, o)]
        some += (b - a) * inside[0]
        only += (b - a) * (inside[0] and not inside[1])
    return Overlap(only, some)


def spans(job: Mapping[str, Any], whole_tree: bool) -> list[tuple[float, float]]:
    return [(when(at) - s, when(at)) for at, name, s in job.get("modules", []) if (WHOLE_TREE.match(name) is not None) == whole_tree]


def split_build(job: Mapping[str, Any], start: float, end: float) -> list[Segment]:
    whole, mine = spans(job, True), spans(job, False)
    changed = overlap(start, end, mine, []).some
    only_whole = overlap(start, end, whole, mine).only
    return [Segment(REPLAY, end - start - changed - only_whole), Segment(CHANGED, changed), Segment(WHOLE, only_whole)]


def split_restore(job: Mapping[str, Any], start: float, end: float) -> list[Segment]:
    """restore-build is one step for GitHub; its log says when the download began, after the toolchain."""
    downloads = [when(at) for at, what in job.get("marks", []) if what.startswith("actions/download-artifact") and start <= when(at) <= end]
    cut = downloads[0] if downloads else start
    return [Segment(TOOLCHAIN, cut - start), Segment(FETCH, end - cut)]


def split_tests(job: Mapping[str, Any], start: float, end: float) -> list[Segment]:
    """One segment for each test file, by the times at which they passed."""
    out, at = [], start
    for stamp, name, _ in job.get("self_tests", []):
        t = min(max(when(stamp), at), end)
        out.append(Segment(SELF_TEST, t - at, name.removeprefix("scripts/checks.d/").removesuffix(".sh")))
        at = t
    return [*out, Segment(SELF_TEST, end - at, "the rest")]


def segments_of(job: Mapping[str, Any]) -> tuple[Segment, ...]:
    k, at, end = kind(job["name"]), when(job["started"]), when(job["completed"])
    default = {"scripts": SOURCES, "agda": AGDA, "all green": GREEN}.get(k, SETUP)
    out: list[Segment] = []
    for name, conclusion, a, b in job["steps"]:
        if conclusion == "skipped" or a is None or b is None:
            continue
        start, stop = min(max(when(a), at), end), min(max(when(b), at), end)
        out.append(Segment(SETUP, start - at))
        if name == "Build":
            out += split_build(job, start, stop)
        elif name.endswith("restore-build"):
            out += split_restore(job, start, stop)
        elif name.startswith("Self-test the checks"):
            out += split_tests(job, start, stop)
        else:
            overhead = name.startswith(("Set up", "Post", "Complete", "Run actions/checkout"))
            out.append(Segment(SETUP if overhead else STEP_STAGE.get(name, default), stop - start))
        at = stop
    out.append(Segment(SETUP, end - at))
    assert all(s.seconds >= 0 for s in out) and abs(sum(s.seconds for s in out) - (end - when(job["started"]))) < 1e-6
    return tuple(s for s in out if s.seconds)


def run_of(checks: Mapping[str, Any]) -> Run:
    """The run's graph. Requires a first attempt: a second one has the first one's times beside its own."""
    assert checks["attempt"] == 1
    began = when(checks["created"])
    raw = {j["name"]: j for j in checks["jobs"] if j["conclusion"] != "skipped"}
    jobs: dict[str, Job] = {}
    for name, j in raw.items():
        needs = tuple(n for n in raw if kind(n) in NEEDS[kind(name)])
        ready = max((when(raw[n]["completed"]) for n in needs), default=began)
        jobs[name] = Job(name, needs, when(j["started"]) - ready, segments_of(j))
    run = Run(jobs)
    ends = run.ends()       # the model gives back what was observed
    assert all(abs(ends[n] - (when(j["completed"]) - began)) < 1e-6 for n, j in raw.items())
    return run


def replays(job: Mapping[str, Any]) -> list[float]:
    """The part of restore-build that unpacks the store and runs `lake build`: from its mark to the next one."""
    if kind(job["name"]) not in ("audit", "imports", "self-test"):
        return []
    marks = job.get("marks", [])
    return [when(b[0]) - when(a[0]) for a, b in zip(marks, marks[1:]) if a[1].startswith('mkdir -p "$LAKE_CACHE_DIR"')]


@dataclass(frozen=True)
class Landing:
    pr: int
    route: str
    layout: str                 # ci.yml's blob
    run: Run
    build: Mapping[str, Any] | None     # the build job as recorded
    replays: tuple[float, ...]  # see `replays`
    main_minutes: float         # machine time of `main`'s own run on the merge
    before: float | None        # from its selection to the run's creation, if the queue's log has it and it came first
    after: float                # from the verdict to the merge

    @property
    def compiled(self) -> tuple[int, int]:
        """Modules compiled: the change's, and the audit's."""
        names = [m[1] for m in (self.build or {}).get("modules", [])]
        whole = sum(WHOLE_TREE.match(n) is not None for n in names)
        return len(names) - whole, whole


def minutes(jobs: Iterable[Mapping[str, Any]]) -> float:
    return sum(when(j["completed"]) - when(j["started"]) for j in jobs if j["conclusion"] != "skipped") / 60


def route_of(files: Sequence[str]) -> str:
    s = change_routes.suites(files)
    return {(True, True): "mixed", (True, False): "Lean only", (False, True): "Agda only", (False, False): "documentation"}[s.lean, s.agda]


def read(path: Path) -> tuple[list[Landing], list[int]]:
    """The landings, and the pull requests left out because a job was run again."""
    out, left = [], []
    for x in json.loads(gzip.decompress(path.read_bytes()))["landings"]:
        c = x["checks"]
        if c["attempt"] != 1:
            left.append(x["pr"])
            continue
        run = run_of(c)
        created = when(c["created"])
        before = None if x["selected"] is None or when(x["selected"]) > created else created - when(x["selected"])
        build = next((j for j in c["jobs"] if j["name"] == "build" and j["conclusion"] == "success"), None)
        out.append(Landing(x["pr"], route_of(x["files"]), x["workflow"], run, build,
                           tuple(t for j in c["jobs"] for t in replays(j)), minutes(x["main"]["jobs"]), before, when(x["landed"]) - created - run.length()))
    return out, left


# ---------------------------------------------------------------------------------------------------------------
# What if.

NO_BUILD_NEEDED: Final = ("152-I18-closers", "141-CB1-store")    # they compile projects of their own, from sources alone


def early_sources(run: Run) -> Run:
    """The self-tests that need no build of the library in a job of their own that needs `changes` only, and so runs beside
    `build`. The new job waits as `build` did, and gets its checkout and toolchain times."""
    if "build" not in run.jobs:
        return run
    moved = tuple(s for j in run.jobs.values() for s in j.segments if s.what in NO_BUILD_NEEDED)
    build = run.jobs["build"]
    start = tuple(s for s in build.segments if s.stage in (SETUP, TOOLCHAIN))
    rest = run.change(lambda s: 0.0 if s.what in NO_BUILD_NEEDED else s.seconds).jobs
    new = Job("self-test (sources)", build.needs, build.wait, start + moved)
    green = rest["all green"]
    return Run({**rest, new.name: new, "all green": replace(green, needs=(*green.needs, new.name))})


def faster_replay(run: Run, seconds: float) -> Run:
    """The build step's time with nothing compiling cut to `seconds`."""
    return run.change(lambda s: min(s.seconds, seconds) if s.stage == REPLAY else s.seconds)


# ---------------------------------------------------------------------------------------------------------------
# Tables.

def spread(xs: Sequence[float]) -> str:
    return f"{statistics.median(xs):.0f} ({min(xs):.0f} to {max(xs):.0f})" if xs else "-"


def table(head: Sequence[str], rows: Iterable[Sequence[object]]) -> None:
    print("| " + " | ".join(head) + " |\n|" + "---|" * len(head))
    for r in rows:
        print("| " + " | ".join(map(str, r)) + " |")
    print()


def report(landings: list[Landing], left: list[int]) -> None:
    by: dict[str, list[Landing]] = defaultdict(list)
    for x in landings:
        by[x.route].append(x)
    routes = [r for r in ("Lean only", "mixed", "Agda only", "documentation") if by[r]]
    print(f"{len(landings)} landings; left out, a job was run again: {left}\n\n## Seconds, median (range), by route\n")
    table(["Route", "Landings", CHOOSE, "checks", MERGE],
          [[r, len(by[r]), spread([x.before for x in by[r] if x.before is not None]), spread([x.run.length() for x in by[r]]),
            spread([x.after for x in by[r]])] for r in routes])
    print("Machine minutes of the landing's run, and of `main`'s run after it (on no landing's path):\n")
    table(["Route", "the landing's", "`main`'s"], [[r, spread([sum(j.runs for j in x.run.jobs.values()) / 60 for x in by[r]]),
                                                  spread([x.main_minutes for x in by[r]])] for r in routes])
    print("## Last job before the verdict\n")
    for r in routes:
        print(f"- {r}: " + ", ".join(f"{n} {c}" for n, c in Counter(x.run.chain()[-2].name for x in by[r]).most_common()))
    print("\n## Mean seconds on the longest chain (means add up)\n")
    shares = {r: [by_stage(x.run.chain()) for x in by[r]] for r in routes}
    table(["Stage", *routes], [[s, *(f"{statistics.fmean(c[s] for c in shares[r]):.0f}" for r in routes)] for s in STAGES if s not in (CHOOSE, MERGE)]
          + [["all", *(f"{statistics.fmean(x.run.length() for x in by[r]):.0f}" for r in routes)]])

    layouts = {x.layout for x in landings if any(n.startswith("self-test") and "d" in n[-3:] for n in x.run.jobs)}
    now = [x for x in landings if x.layout in layouts and x.build is not None and x.route == "Lean only"]
    warm = [x for x in now if x.compiled[0] <= 40]
    print(f"## Most that a stage could save: the {len(warm)} Lean only landings with four groups of self-tests and at most 40 modules of the "
          f"change's own compiled (of {len(now)})\n\nChecks: {spread([x.run.length() for x in warm])} s\n")

    def saved(f: Callable[[Run], Run], xs: Sequence[Landing]) -> str:
        return spread([x.run.length() - f(x.run).length() for x in xs])
    still = [x for x in warm if sum(x.compiled) == 0]
    some = [x for x in warm if sum(x.compiled)]
    rows: list[Sequence[object]] = []

    def row(name: str, f: Callable[[Run], Run]) -> None:
        busy = [sum(s.seconds for j in x.run.jobs.values() for s in j.segments) - sum(s.seconds for j in f(x.run).jobs.values() for s in j.segments)
                for x in warm]
        rows.append([name, saved(f, warm), saved(f, still), saved(f, some), f"{statistics.median(busy) / 60:.1f}"])
    for stage in (SETUP, TOOLCHAIN, FETCH, REPLAY, CHANGED, WHOLE, STORE, AUDIT, COVERAGE, IMPORTS, SELF_TEST, SOURCES):
        row(stage, lambda r, stage=stage: r.without(stage))     # type: ignore[misc]
    row(WAIT, Run.without_waits)
    row("both compiling stages", lambda r: r.without(CHANGED, WHOLE))
    row("the two self-tests that need no build, run beside it", early_sources)
    row(f"{REPLAY}, at most 5 s", lambda r: faster_replay(r, 5))
    row("the last two together", lambda r: early_sources(faster_replay(r, 5)))
    table(["Without", "all", f"nothing compiled ({len(still)})", f"something compiled ({len(some)})", "machine minutes"], rows)

    print("## The build step\n")
    bounds = [overlap(when(b["started"]), when(b["completed"]), spans(b, True), spans(b, False)) for x in some if (b := x.build)]
    print(f"- Compiling the audit's modules, bounds: alone {spread([o.only for o in bounds])} s, at all {spread([o.some for o in bounds])} s; "
          f"modules {spread([float(x.compiled[1]) for x in some])}")
    print(f"- The step with nothing compiled: {spread([s.seconds for x in still for s in x.run.jobs['build'].segments if s.stage == REPLAY])} s")
    again = [t for x in warm for t in x.replays]
    print(f"- Unpacking and replaying the same build in a check job: {spread(again)} s ({len(again)} jobs)\n")
    print("## Self-tests\n")
    tests: dict[str, list[float]] = defaultdict(list)
    for x in warm:
        for name, j in x.run.jobs.items():
            for s in j.segments:
                if s.stage == SELF_TEST:
                    tests[f"{name} {s.what}"].append(s.seconds)
    table(["Test", "seconds"], [[n, spread(v)] for n, v in sorted(tests.items(), key=lambda t: -statistics.median(t[1])) if statistics.median(v) >= 10])


def one(x: Landing) -> None:
    c = x.compiled
    print(f"#{x.pr}, {x.route}: checks {x.run.length():.0f} s; compiled {c[0]} modules of the change and {c[1]} of the audit")
    for j in x.run.chain():
        print(f"  {j.name}: waits {j.wait:.0f} s, runs {j.runs:.0f} s")
        for stage, t in by_stage([replace(j, wait=0.0)]).items():
            if t:
                print(f"    {t:4.0f}  {stage}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--pr", type=int)
    pr: int | None = parser.parse_args().pr
    landings, left = read(DATA)
    if pr is None:
        report(landings, left)
        return 0
    chosen = [x for x in landings if x.pr == pr]
    for x in chosen:
        one(x)
    return 0 if chosen else 2


if __name__ == "__main__":
    sys.exit(main())
