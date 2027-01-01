#!/usr/bin/env python3
"""Batches: up to eight ready changes tested and landed together, never Lean with Agda. A pilot of ten batches (Tim, 25 December)
was green ten times out of ten; since 26 December the same rules hold without that limit, and since then for up to eight changes instead of
four (Tim).

The rule is the one replayed in doc/reports/REPORT-I36.md 4.4, the design doc/reports/REPORT-I35.md, and what GitHub does with
such a landing doc/reports/REPORT-I35-REHEARSAL.md. Nothing is decided here anew: the scheduler is scripts/i35/batch.py (form, test, halve,
land, journal), and who is tested alone is scripts/i27/pair.py with integrate.py's B2. This file is their host on GitHub:

    1. Whenever a younger change that fits is ready too, the oldest is tested together with up to seven such ones. To fit is: the
       same kind (Lean only, or Agda only), no common file, none that rebuilds a module which another changes, no conflict.
       Otherwise the oldest is landed alone by integrate.py, as before. Nobody waits for company.
    2. A batch is a branch from `main` with each exact, reviewed head merged in order, on a pull request of its own. All of CI
       runs on it. It lands by one merge of that pull request, and GitHub then shows each change as merged.
    3. A red batch is halved, the older half first, each half on what then is `main`. A change that fails alone goes back to
       its thread. A download that the server refused (5xx) is tried once more. Anything else that isn't green stops it.
    4. It ends at the first stop rule (`ended`), which looks at every batch in the journal. Then the changes land one at a time,
       and Tim hears why. Going on after that is his word, and a new journal. Time in which this program didn't run, because the
       machine slept or the program was stopped, isn't a batch's cost (Tim, 28 December): `Pulse` notes it in the journal.

Usage:
    scripts/batch_pilot.py --journal FILE [--log FILE] [--poll S] [--ahead PR:REASON ...] [--blocked PR:BY ...] PR [PR ...]
    scripts/batch_pilot.py --journal FILE --report
    scripts/batch_pilot.py --journal FILE --resume       after a halt that a person looked into
It replaces scripts/integrate.py while it runs: one of the two at a time. Exit codes as there. The journal is the pilot's
only memory; it may be stopped anywhere and started again with the same one. Beside it, FILE.beat says when the program last ran.
Its tests: scripts/test_batch_pilot.py.
"""
from __future__ import annotations

import argparse
import contextlib
import functools
import itertools
import json
import os
import re
import statistics
import subprocess
import sys
import threading
import time
from collections.abc import Callable, Iterable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Final

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE / "i35"), str(HERE / "i27")]
import batch                              # noqa: E402  scripts/i35: the scheduler
import change_routes                      # noqa: E402
import integrate                          # noqa: E402
import integration_record as record       # noqa: E402
import main_checks                        # noqa: E402
import pair                               # noqa: E402  scripts/i27: which paths keep a change to itself
from batch import Candidate, Conflict, Entry, Form, Line, Member, Merged, Params, Refused, State, Verdict, World   # noqa: E402

PARAMS: Final = Params(size=8, wait=0.0, retries=1)
ENOUGH: Final = 2                         # changes that fit together, before a batch is made (Tim, 25 December; it was four ready ones)
POLICY: Final = "pilot-2"

# The stop rules of REPORT-I35 5. Its first one, "a change lands later than alone", ends a sound pilot at once; so would two worse
# medians in a row (REPORT-I36 5), replayed on 25 December. The time that the queue is taken for replaces both. (A landing on another base, a change not shown as merged,
# a missing check and a red `main` halt it in batch.py.)
RED_BATCHES: Final = 2
MEMBER_SECONDS: Final = 180.0             # of the queue's time, for each member after the first
SLOWER_FROM: Final = 3                    # batches, before their total time is compared
AROUND_ONE: Final = 84.0                  # what the queue spends around the run of a single change (REPORT-I36 4.1)

BEAT: Final = 5.0                         # seconds between two signs of life
LATE: Final = 60.0                        # and after so many without one, the program wasn't running

PASSING: Final = "a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone"

RETURNED: Final = "returned by its batch"


# ---------------------------------------------------------------------------------------------------------------
# The rules (pure).

def enough(f: Form) -> bool:
    """Whether the form is tested as a batch: at least two fit. An oldest change that is to be tested alone is a form of one."""
    return len(f.members) >= ENOUGH


@dataclass(frozen=True)
class Measured:
    """One batch, when all its members are resolved. Seconds."""
    prs: tuple[int, ...]
    at: float                              # when it was formed
    seconds: tuple[float, ...]             # from then to the landing of each member that landed
    alone: tuple[float, ...]               # ... and as the same changes would have landed one at a time
    whole: float                           # until the last member landed or was returned, less what this program's absence added
    serial: float                          # ... and one at a time, the returned ones too
    red: bool                              # a check failed for a reason of the changes
    tests: int
    around: float | None                   # the queue's own time around the run, while this program ran; None unless one run landed all of them

    @property
    def each(self) -> float | None:
        """What each further member cost the queue."""
        return None if self.around is None else (self.around - AROUND_ONE) / (len(self.prs) - 1)

    @property
    def oldest(self) -> float | None:
        """How much later the oldest member landed than it would have alone. It waits for its companions, so the median hides it."""
        return self.seconds[0] - self.alone[0] if self.seconds else None


def ended(done: Sequence[Measured]) -> str | None:
    """Why no more batches are made, or None."""
    if (red := sum(m.red for m in done)) >= RED_BATCHES:
        return f"{red} red batches"
    if any(m.each is not None and m.each > MEMBER_SECONDS for m in done):
        return f"a further member cost the queue more than {MEMBER_SECONDS:.0f} seconds"
    if len(done) >= SLOWER_FROM and (more := sum(m.whole - m.serial for m in done)) > 0:
        return f"{len(done)} batches took the queue {more / 60:.0f} minutes longer than one at a time"
    return None


def serially(runs: Sequence[float]) -> tuple[float, ...]:
    """When changes with these runs would have landed one after another."""
    return tuple(itertools.accumulate(r + AROUND_ONE for r in runs))


@dataclass(frozen=True)
class Job:
    name: str
    conclusion: str | None
    failed_step: str | None
    log: str = ""


DOWNLOAD: Final = re.compile(r"curl: \(\d+\) The requested URL returned error: 5\d\d\n[^\n]*##\[error\]Process completed with exit code")
# The step that fetches the build's store has a limit in ci.yml (I42). The words are the runner's own: it says
# the first of a step inside a composite action, as every step of this one is, and the second of a step of the job.
RESTORE: Final = "Run ./.github/actions/restore-build"
STALLED: Final = re.compile(r"##\[error\]The action (?:has timed out\.|'" + re.escape(RESTORE) + r"' has timed out after \d+ minutes)")


def not_fetched(j: Job) -> str | None:
    """Why the job never got its files, if its log shows that the change isn't the reason."""
    if DOWNLOAD.search(j.log):
        return "a download was refused (5xx)"
    return "the store didn't come in time" if j.failed_step == RESTORE and STALLED.search(j.log) else None


def why_red(jobs: Iterable[Job]) -> tuple[batch.Kind, str]:
    """What a red run says. Only a failure with a known outside cause is transient, and only if every one is; a job that was
    lost, timed out or failed without a failed step is unknown, which a person looks at."""
    bad = [j for j in jobs if j.name != integrate.REQUIRED_CHECK and j.conclusion not in ("success", "skipped", "neutral")]
    names = ", ".join(sorted(j.name for j in bad))
    if not bad:
        return "unknown", "red, and no job failed"
    if any(j.conclusion == "cancelled" for j in bad):
        return "cancelled", names
    if any(j.conclusion != "failure" or j.failed_step is None for j in bad):
        return "unknown", names
    causes = {not_fetched(j) for j in bad}
    if None not in causes:
        return "transient", f"{names}: " + " and ".join(sorted(c for c in causes if c is not None))
    return "product", names


# ---------------------------------------------------------------------------------------------------------------
# The journal: one JSON object a line, `measured` lines between the scheduler's own.

@dataclass(frozen=True)
class Noted:
    """The records of the changes say what this landing did. Until this line stands, that is owed, also after a restart."""
    at: float
    key: str


@dataclass(frozen=True)
class Order:
    """Stands before each `Formed`: its members and the changes that they go ahead of, the oldest first, and since when each was ready."""
    at: float
    prs: tuple[int, ...]
    ready: tuple[float, ...]


@dataclass(frozen=True)
class Idle:
    """The program didn't run from `since` until `at`: the machine slept, or the program was stopped."""
    at: float
    since: float


OURS: Final = (Measured, Noted, Order, Idle)
Ours = Measured | Noted | Order | Idle
Span = tuple[float, float]                # from, to
KINDS: Final[dict[str, type[Any]]] = {t.__name__: t for t in (
    batch.Formed, batch.Built, batch.Testing, batch.Landing, batch.NotMerged, batch.Landed, batch.Split, batch.Returned, batch.Stale,
    batch.Halted, batch.Resumed, *OURS)}


def encode(line: Line | Ours) -> str:
    return json.dumps({"kind": type(line).__name__, **asdict(line)})


def decode(text: str) -> Line | Ours:
    d = json.loads(text)
    kind = KINDS[d.pop("kind")]
    if kind is batch.Built:
        c = d["candidate"]
        d["candidate"] = Candidate(**{**c, "members": tuple(Member(**m) for m in c["members"]), "checks": tuple(c["checks"])})
    line: Line | Ours = kind(**{k: tuple(v) if isinstance(v, list) else v for k, v in d.items()})
    return line


WRITING: Final = threading.Lock()         # the loop and the pulse write to the same journal


@dataclass
class File:
    path: Path

    def every(self) -> list[Line | Ours]:
        with WRITING:
            text = self.path.read_text() if self.path.exists() else ""
        return [decode(l) for l in text.splitlines()]

    def read(self) -> Sequence[Line]:
        return [l for l in self.every() if not isinstance(l, OURS)]

    def write(self, line: Line | Ours) -> None:
        text = encode(line)
        assert decode(text) == line, "a line reads back as it was written"
        with WRITING, self.path.open("a", encoding="utf-8") as f:
            f.write(text + "\n")
        print(text, flush=True)


@dataclass
class Pulse:
    """Signs of life in a file beside the journal. A gap between two of them is written to the journal as `Idle`, by the program that
    slept or by the next one."""
    journal: File
    clock: Callable[[], float] = time.time
    beating: threading.Lock = field(default_factory=threading.Lock)       # one sign at a time: reads the last, writes the gap, writes the new

    @property
    def path(self) -> Path:
        return self.journal.path.with_name(self.journal.path.name + ".beat")

    def beat(self) -> None:
        """Afterwards the journal has every gap until now, whichever thread woke first."""
        with self.beating:
            now = self.clock()
            if self.path.exists() and now - (last := float(self.path.read_text())) > LATE:
                self.journal.write(Idle(now, last))      # before the new sign: a stop between the two repeats the line, and loses nothing
            new = self.path.with_name(self.path.name + ".new")
            new.write_text(repr(now))
            os.replace(new, self.path)                   # whole, or not at all

    def keep(self, stop: threading.Event) -> None:
        try:
            while not stop.wait(BEAT):
                self.beat()
        except BaseException as e:
            # Without its signs this program would pass for idle. It may be stopped anywhere, so it stops.
            print(f"pilot: stopped: no sign of life could be written: {e}", file=sys.stderr, flush=True)
            os._exit(1)

    @contextlib.contextmanager
    def going(self) -> Iterator[None]:
        self.beat()
        stop = threading.Event()
        thread = threading.Thread(target=self.keep, args=(stop,), daemon=True)
        thread.start()
        try:
            yield
        finally:
            stop.set()
            thread.join()


def uncovered(whole: Span, spans: Iterable[Span]) -> float:
    """How much of `whole` lies in none of the spans."""
    left, at = 0.0, whole[0]
    for a, b in sorted(spans):
        left += max(0.0, min(a, whole[1]) - at)
        at = max(at, min(b, whole[1]))
    left += whole[1] - at
    assert 0.0 <= left <= whole[1] - whole[0]
    return left


def measure(lines: Sequence[Line], idle: Sequence[Idle], ci_spans: Callable[[str], Sequence[Span]], own_run: Callable[[int], float]) -> Measured:
    """The last batch of the journal. `idle`: when this program didn't run. `ci_spans`: when CI ran on this commit, each attempt.
    `own_run`: the length of the change's own last run. Idle time during a run of the batch delayed nothing; the rest is no cost of it."""
    start = max(i for i, l in enumerate(lines) if isinstance(l, batch.Formed))
    formed, rest = lines[start], lines[start + 1:]
    assert isinstance(formed, batch.Formed)
    built = {l.candidate.key: l.candidate for l in rest if isinstance(l, batch.Built)}
    when = {n: l.at - formed.at for l in rest if isinstance(l, batch.Landed) for n in built[l.key].prs}
    landings = [l for l in rest if isinstance(l, batch.Landing)]
    tests = sum(isinstance(l, batch.Testing) for l in rest)
    order = [n for n in formed.group if n in when]
    ends = [l.at - formed.at for l in rest if isinstance(l, (batch.Landed, batch.Returned))]
    runs = {n: own_run(n) for n in formed.group}
    span, slept = (formed.at, formed.at + max(ends)), [(i.since, i.at) for i in idle]
    # Every candidate that was tested, also one given up because `main` moved.
    ci = [x for key in dict.fromkeys(l.key for l in rest if isinstance(l, batch.Testing)) for x in ci_spans(built[key].commit)]
    awake = uncovered(span, [*ci, *slept])                 # the queue's own time
    clean = tests == 1 and len(landings) == 1 and set(when) == set(formed.group)
    assert ci or not clean, "what landed was tested"
    return Measured(formed.group, formed.at, tuple(when[n] for n in order), serially([runs[n] for n in order]),
                    max(ends) - (uncovered(span, ci) - awake), serially(list(runs.values()))[-1],
                    any(isinstance(l, batch.Split) or isinstance(l, batch.Returned) and l.run != "" for l in rest), tests,
                    awake if clean else None)


# ---------------------------------------------------------------------------------------------------------------
# The host: GitHub, and a clone.

class Incident(RuntimeError):
    """Something that only a person may judge. The process ends; the journal says what was announced."""


def build(base: str, members: Sequence[tuple[int, str, str]], cwd: str | None = None) -> str | Conflict:
    """B3, for any number: each exact head merged on `base` in order, as git merges it. Nothing is resolved or written. The same
    base and heads always make the same commit. `members`: number, head, message."""
    date = integrate.git("show", "-s", "--format=%cI", base, cwd=cwd)
    env = {**integrate.CANDIDATE_IDENTITY, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date}
    tip = base
    for pr, head, message in members:
        merge = integrate.text_merge([tip, head], cwd)
        if merge.conflicted:
            return Conflict(pr, ", ".join(sorted(merge.conflicted)[:3]))
        tip = integrate.git("commit-tree", merge.tree, "-p", tip, "-p", head, "-m", message, env=env, cwd=cwd)
    return tip


def exactly(base: str, tip: str, heads: Iterable[str], cwd: str | None = None) -> bool:
    """The batch changes what its members change, and nothing else."""
    def paths(*spec: str) -> frozenset[str]:
        return frozenset(integrate.git("diff", "--name-only", "--no-renames", *spec, cwd=cwd).splitlines())
    return paths(base, tip) == frozenset(p for h in heads for p in paths(f"{base}...{h}"))


@functools.cache
def files_of(main: str, head: str) -> frozenset[str]:
    return integrate.change_files(main, head)


@functools.cache
def rebuilt(rev: str, files: frozenset[str]) -> frozenset[str]:
    return integrate.rebuild_set(rev, files)


# The Agda audit is run by agda/scripts/check.sh and lives in a study's directory. A step's own list of modules is no part of it.
AGDA_AUDIT: Final = re.compile(r"^agda/caf3/(?!inventory/[^/]+\.tsv$)")


@functools.cache
def why_alone(main: str, head: str) -> str | None:
    """Why this change is tested alone on this `main` (B2, with the study's two relaxations: Agda, and a study's own scripts)."""
    files = files_of(main, head)
    suites = change_routes.suites(files)
    if suites.none:
        return "documents only: its own run is short"
    if suites.lean and suites.agda:
        return "Lean and Agda together"
    tip = build(main, [(0, head, "alone")])
    if isinstance(tip, Conflict):
        return f"a conflict with main in {tip.why}"
    if not exactly(main, tip, [head]):
        return "a part of it is on main already"                # in a batch it would look like an incident
    if any(AGDA_AUDIT.match(p) for p in files):
        return "the Agda audit's own programs"
    own = pair.own_directories(main, tip, files)
    if kinds := sorted({w for p in files if (w := pair.excluded(p, own, pair.PROPOSED)) is not None}):
        return " and ".join(kinds)
    if integrate.memo_touched(sorted(files), integrate.memo_paths()):
        return "the memo comparison's paths"
    if (near := len(rebuilt(tip, files))) >= integrate.NEAR_ROOT:
        return f"near the root: {near} modules"
    return None


@functools.cache
def why_apart(main: str, a: str, b: str) -> str | None:
    """Why two changes, neither of which is tested alone, may not share a batch."""
    x, y = files_of(main, a), files_of(main, b)
    if change_routes.suites(x) != change_routes.suites(y):
        return "not of the same kind"
    if both := sorted(x & y):
        return f"both touch {both[0]}"
    tip = build(main, [(0, a, "a"), (0, b, "b")])
    if isinstance(tip, Conflict):
        return f"conflict in {tip.why}"
    for this, other in ((x, y), (y, x)):
        if hit := sorted(rebuilt(tip, this) & {m for m in map(integrate.module_of, other) if m is not None}):
            return f"depends: {hit[0]}"
    return None


def epoch(t: str) -> float:
    return datetime.fromisoformat(t.replace("Z", "+00:00")).timestamp()


@dataclass
class GitHub:
    """batch.Hub. Only `test` and `merge` change anything there, and both do nothing new when asked again."""
    q: integrate.Queue
    main: str = ""
    seen: dict[int, Entry] = field(default_factory=dict)       # the last look at what may be landed
    landing: tuple[int, ...] = ()                              # landed, and not yet seen as merged
    waiting: list[record.Waiting] = field(default_factory=list)     # ... and at every open change

    @property
    def repo(self) -> str:
        return self.q.repo

    def branch(self, c: Candidate) -> str:
        ref = f"{integrate.BATCH_PREFIX}{c.key}"
        assert integrate.is_batch_branch(ref), ref   # or it would neither be left out of the queue nor closed when given up
        return ref

    def request(self, c: Candidate) -> dict[str, Any] | None:
        """The candidate's own pull request."""
        found = integrate.gh([f"repos/{self.repo}/pulls?state=all&head={self.repo.split('/')[0]}:{self.branch(c)}"])
        assert len(found) <= 1, "a candidate has one pull request"
        return dict(found[0]) if found else None

    def observe(self, active: batch.Active | None) -> World:
        red = main_checks.red_text(integrate.main_states(self.repo))
        self.waiting = self.q.look()
        self.main = integrate.main_sha(self.repo)
        wanted = [w for w in self.waiting if w.pr in self.q.left and w.ready is not None and w.blocked is None
                  and (active is None or w.pr in active.candidate.prs)]
        with ThreadPoolExecutor(4) as pool:
            good = list(pool.map(lambda w: self.q.confirmed(w.pr) and self.green(w.pr), wanted))
            entries = list(pool.map(self.entry, [w for w, ok in zip(wanted, good) if ok]))
        self.seen = {e.pr: e for e in entries}
        policy = f"{POLICY}:{integrate.git('rev-parse', 'origin/main:.github/workflows/ci.yml')[:12]}"
        verdict, landed_as = None, None
        if active is not None and active.attempt > 0 and (own := self.request(active.candidate)) is not None:
            verdict = self.verdict(active.candidate.commit, active.attempt)
            merged = integrate.merged_as(self.repo, int(own["number"]))
            landed_as = None if merged is None else self.checked(active.candidate, merged)
        return World(self.main, red, self.seen, policy, verdict, landed_as, frozenset(self.reconcile()))

    def green(self, number: int) -> bool:
        """A refresh keeps a change's readiness while its own checks still run. A member's own checks have passed."""
        return any(c.name == integrate.REQUIRED_CHECK and c.completed and c.conclusion == "success"
                   for c in integrate.checks_on(self.repo, self.q.seen[number].head))

    def reconcile(self) -> tuple[int, ...]:
        self.landing = tuple(n for n in self.landing if not integrate.gh([f"repos/{self.repo}/pulls/{n}"])["merged"])
        return self.landing

    def entry(self, w: record.Waiting) -> Entry:
        assert w.ready is not None
        head = self.q.seen[w.pr].head
        return Entry(w.pr, head, integrate.frozen_head(self.repo, w.pr), w.ready.timestamp(), alone=why_alone(self.main, head))

    def outside(self, f: Form) -> list[int]:
        """The older changes that the form goes ahead of and that weren't offered: this run may not land them, or their own checks run
        again. They count as passed (K3)."""
        youngest = max(batch.age(e) for e in f.members)
        return [w.pr for w in self.waiting if w.pr not in self.seen and w.ready is not None and w.blocked is None
                and (w.ready.timestamp(), w.pr) < youngest and self.q.confirmed(w.pr)]

    def joins(self, members: tuple[Entry, ...], e: Entry) -> str | None:
        return next((f"#{m.pr}: {why}" for m in members if (why := why_apart(self.main, m.head, e.head)) is not None), None)

    def verdict(self, commit: str, attempt: int) -> Verdict | None:
        try:
            run = integrate.newest_ci_run(self.repo, commit)
        except integrate.ApiError:
            return None                          # GitHub doesn't show one yet; `test` is asked again, and changes nothing
        r = integrate.gh([f"repos/{self.repo}/actions/runs/{run}"])
        if r["status"] != "completed":
            return Verdict("running", str(run), commit)
        if int(r["run_attempt"]) < attempt:
            return None                          # announced, and never begun: `test` asks for it again
        if r["conclusion"] == "success":
            checks = integrate.checks_on(self.repo, commit)
            if any(not c.completed for c in checks):
                return Verdict("running", str(run), commit)
            if red := [c.name for c in checks if c.conclusion not in ("success", "skipped", "neutral")]:
                return Verdict("unknown", str(run), commit, why=f"CI is green, and red: {', '.join(red)}")
            return Verdict("green", str(run), commit, frozenset(c.name for c in checks if c.conclusion == "success"))
        kind, why = why_red(self.jobs(run))
        return Verdict(kind, str(run), commit, why=why)

    def jobs(self, run: int) -> list[Job]:
        out: list[Job] = []
        for j in integrate.gh_pages_of(f"repos/{self.repo}/actions/runs/{run}/jobs", "jobs"):
            step = next((str(s["name"]) for s in j.get("steps") or () if s["conclusion"] == "failure"), None)
            text = main_checks_log(self.repo, int(j["id"])) if j["conclusion"] == "failure" else ""
            out.append(Job(str(j["name"]), j["conclusion"], step, text))
        return out

    def build(self, base: str, members: tuple[Entry, ...], policy: str) -> Candidate | Conflict:
        # Nothing that GitHub lets one edit goes into a message: the same members on the same base are the same commit.
        tip = build(base, [(e.pr, e.head, f"Merge pull request #{e.pr} at {e.head[:10]}") for e in members])
        if isinstance(tip, Conflict):
            return tip
        if not exactly(base, tip, [e.head for e in members]):
            raise Incident(f"{tip[:10]} doesn't change exactly what its members change")
        return Candidate(base, tuple(Member(e.pr, e.head, e.review) for e in members), tip, integrate.git("rev-parse", f"{tip}^{{tree}}"),
                         (integrate.REQUIRED_CHECK,), policy)

    def test(self, candidate: Candidate, attempt: int) -> None:
        own = self.request(candidate)
        if own is None:
            integrate.git("push", "-q", "origin", f"{candidate.commit}:refs/heads/{self.branch(candidate)}")
            integrate.gh(["-X", "POST", f"repos/{self.repo}/pulls", "-f", f"title=Batch: {names(candidate.prs)}", "-f",
                          f"head={self.branch(candidate)}", "-f", "base=main", "-f", f"body={body(candidate)}"])
            return
        if own["state"] != "open" and not own.get("merged_at"):        # the same candidate again, after it had been given up
            integrate.gh(["-X", "PATCH", f"repos/{self.repo}/pulls/{own['number']}", "-f", "state=open"])
        if attempt > 1:
            run = integrate.newest_ci_run(self.repo, candidate.commit)
            r = integrate.gh([f"repos/{self.repo}/actions/runs/{run}"])
            if int(r["run_attempt"]) < attempt and r["status"] == "completed":
                integrate.gh(["-X", "POST", f"repos/{self.repo}/actions/runs/{run}/rerun-failed-jobs"])

    def merge(self, candidate: Candidate, expected_base: str) -> Merged | Refused:
        """One merge, with the head pinned. That `main` is still the base is GitHub's to enforce ("up to date before merging",
        administrators included, since 25 December); it is read once more here to spare it a request."""
        own = self.request(candidate)
        if own is None or own["head"]["sha"] != candidate.commit:
            return Refused("the batch's branch isn't the commit that was tested")
        if (main := integrate.main_sha(self.repo)) != expected_base:
            return Refused(f"main moved to {main[:10]}")
        number = int(own["number"])
        try:
            integrate.gh(["-X", "PUT", f"repos/{self.repo}/pulls/{number}/merge", "-f", "merge_method=merge", "-f", f"sha={candidate.commit}",
                          "-f", f"commit_title=Merge pull request #{number} from {self.repo.split('/')[0]}/{self.branch(candidate)}",
                          "-f", f"commit_message={message(candidate.members)}"])
        except integrate.ApiError as e:
            if integrate.REFUSED.search(str(e)) and integrate.merged_as(self.repo, number) is None:
                return Refused(str(e)[:300])
            raise                                # no answer: the next look asks the pull request what became of it
        merged = integrate.merged_as(self.repo, number)
        if merged is None:
            raise integrate.ApiError("merged, and GitHub doesn't show it yet")
        return Merged(self.checked(candidate, merged))

    def checked(self, c: Candidate, merged: integrate.Merged) -> str:
        if merged.parents != (c.base, c.commit):
            raise Incident(f"landed as {merged.commit[:10]} on {merged.parents[0][:10]}, not on the tested {c.base[:10]} (N1)")
        return merged.commit

    def tidy(self) -> None:
        """Closes the pull request of a batch that was given up. Its branch stays: this account can't delete one here."""
        for p in integrate.gh_pages(f"repos/{self.repo}/pulls?state=open"):
            if integrate.is_batch_branch(str(p["head"]["ref"])):
                integrate.gh(["-X", "PATCH", f"repos/{self.repo}/pulls/{p['number']}", "-f", "state=closed"])

    def ci_spans(self, commit: str) -> list[Span]:
        """Each attempt of each run of CI on this commit. None if a test was announced and never begun."""
        runs = integrate.gh([f"repos/{self.repo}/actions/runs?head_sha={commit}&event=pull_request&per_page=50"])["workflow_runs"]
        attempts = [integrate.gh([f"repos/{self.repo}/actions/runs/{r['id']}/attempts/{n}"])
                    for r in runs if r["name"] == "CI" for n in range(1, int(r["run_attempt"]) + 1)]
        return [(epoch(a["run_started_at"]), epoch(a["updated_at"])) for a in attempts]

    def own_run(self, pr: int) -> float:
        head = str(integrate.gh([f"repos/{self.repo}/pulls/{pr}"])["head"]["sha"])
        r = integrate.gh([f"repos/{self.repo}/actions/runs/{integrate.newest_ci_run(self.repo, head)}"])
        return epoch(r["updated_at"]) - epoch(r["run_started_at"])


def main_checks_log(repo: str, job: int) -> str:
    out = subprocess.run(["gh", "api", f"repos/{repo}/actions/jobs/{job}/logs"], capture_output=True, text=True, check=False)
    return out.stdout if out.returncode == 0 else ""       # no log: not shown to be transient


def names(prs: Iterable[int]) -> str:
    return ", ".join(f"#{n}" for n in prs)


def message(members: Sequence[Member]) -> str:
    """The body of the landing's commit. scripts/main_checks.py and scripts/merge-log.py read the trailer, and check it."""
    return f"{len(members)} changes, tested and landed together.\n\n{main_checks.TRAILER}: {' '.join(f'{m.pr}@{m.head}' for m in members)}"


def body(c: Candidate) -> str:
    rows = "\n".join(f"- #{m.pr} at {m.head[:10]}, reviewed there as {m.review[:10]}" for m in c.members)
    return (f"Changes tested together on `main` {c.base[:10]}, each merged at its exact reviewed head, in this order:\n\n{rows}\n\n"
            "Made and landed by `scripts/batch_pilot.py`, the pilot that Tim approved on 25 December (doc/CHECKS.md rule 5). Nothing here is new, "
            "so there is nothing to review: each change was reviewed on its own pull request. **Not to be merged by hand.**\n\n"
            "🤖 Generated with [Claude Code](https://claude.com/claude-code)")


# ---------------------------------------------------------------------------------------------------------------
# The loop.

def run(q: integrate.Queue, prs: Sequence[int], journal: File, params: Params = PARAMS) -> int:
    pulse = Pulse(journal)
    with pulse.going():
        return loop(q, prs, journal, params, pulse)


def loop(q: integrate.Queue, prs: Sequence[int], journal: File, params: Params, pulse: Pulse) -> int:
    # What landed before a restart, alone or in a batch, isn't asked for again.
    q.left, q.by_age = [n for n in prs if integrate.merged_as(q.repo, n) is None], True
    hub = GitHub(q)
    said = journal.every()
    if (last := next((l for l in reversed(said) if isinstance(l, batch.Landed)), None)) is not None:
        hub.landing = next(l.candidate.prs for l in said if isinstance(l, batch.Built) and l.candidate.key == last.key)
    lost = 0
    while True:
        lines = journal.read()
        s = batch.fold(lines)
        if s.halted is not None:
            print(f"pilot: halted: {s.halted}", file=sys.stderr)
            return 1
        q.left = [n for n in q.left if n not in s.landed]
        now = time.time()
        try:
            tell(q, hub, journal)
            if s.active is None and not s.pending:
                hub.tidy()
                if any(isinstance(l, batch.Formed) for l in lines) and len(measured(journal)) < sum(isinstance(l, batch.Formed) for l in lines):
                    pulse.beat()                 # after a sleep this loop may wake before the other thread
                    journal.write(measure(lines, [l for l in journal.every() if isinstance(l, Idle)], hub.ci_spans, hub.own_run))
                if not settled(hub, s, now):
                    lost = 0
                    time.sleep(q.poll / 3)
                    continue
                if not q.left:
                    return 0
                if (outcome := next_one(q, hub, s, journal, params, now)) is not None:
                    return outcome
                lost = 0
                continue
            if s.active is None:
                hub.tidy()                       # what was given up is closed before anything new is made
            action = batch.advance(hub, journal, now, params, hub.joins)
            if isinstance(action, (batch.Merge, batch.Confirm)):
                hub.landing = s.active.candidate.prs if s.active is not None else ()
            lost = 0
            if isinstance(action, (batch.Wait, batch.Test)):       # GitHub takes a moment to show a new run
                time.sleep(q.poll)
        except Incident as e:
            journal.write(batch.Halted(time.time(), f"incident: {e}"))
        except integrate.OBSERVATION_ERRORS as e:
            lost += 1
            integrate.log(q.logpath, {"event": "pilot-error", "error": str(e)[:300], "in_a_row": lost})
            if lost >= 5:
                print(f"pilot: stopped: {type(e).__name__}: {str(e)[:300]}", file=sys.stderr)
                return 1
            time.sleep(q.poll)


def measured(journal: File) -> list[Measured]:
    return [l for l in journal.every() if isinstance(l, Measured)]


def settled(hub: GitHub, s: State, now: float) -> bool:
    """Whether GitHub shows every member of the last batch as merged; one that it doesn't in time is an incident."""
    left = hub.reconcile()
    if left and now >= s.settled + batch.RECONCILE:
        raise Incident(f"{names(left)} landed, and GitHub doesn't show it as merged")
    return not left


def next_one(q: integrate.Queue, hub: GitHub, s: State, journal: File, params: Params, now: float) -> int | None:
    """Nothing is under way: forms a batch, or lands the next change alone. An exit code, or None to go on."""
    w = hub.observe(None)
    if w.red is not None:
        print(f"pilot: stopped: {w.red}", file=sys.stderr)
        return 1
    for n in {n for n, _ in s.returned} & q.seen.keys():       # its thread mends it: a new head is a new change
        if (n, q.seen[n].head) in s.returned:
            q.blocked[n] = RETURNED
        elif q.blocked.get(n) == RETURNED:
            del q.blocked[n]
    over = ended(measured(journal))
    offer = batch.offered(s, w)
    passed = frozenset(n for n in offer if record.overtakes_of(q.seen[n].events))
    # Documents land between two tests, alone and before everything else (Tim, 26 December), so no batch passes one: `choose` takes them.
    papers = [w.pr for w in hub.waiting if w.documents and w.pr in offer]
    f = None if papers else batch.form(offer.values(), now, params, s.landed, s.passed | passed, hub.joins)
    outside = hub.outside(f) if over is None and isinstance(f, Form) and enough(f) else []
    ages = {x.pr: (x.ready.timestamp(), x.pr) for x in hub.waiting if x.ready is not None}
    # Whoever is older than the oldest member is the queue's own case: `choose` weighs what an overtake would cost it.
    if over is None and isinstance(f, Form) and enough(f) and \
            not any(n in s.passed or ages[n] < batch.age(f.members[0]) or record.overtakes_of(q.seen[n].events) for n in outside):
        if over_these := sorted({*f.passed, *outside}, key=lambda n: ages[n]):       # what it costs them is written down (Q5)
            q.overtake(record.Pick(f.members[0].pr, tuple(over_these), PASSING), hub.waiting)
        order = sorted({*(e.pr for e in f.members), *f.passed, *outside}, key=lambda n: ages[n])
        journal.write(Order(now, tuple(order), tuple(ages[n][0] for n in order)))
        integrate.log(q.logpath, {"event": "batch", "members": [e.pr for e in f.members], "left_out": dict(f.left), "ready": len(offer)})
        journal.write(batch.Formed(now, tuple(e.pr for e in f.members), tuple(sorted({*f.passed, *outside}))))
        for e in f.members:
            q.note(e.pr, record.Selected(datetime.now(timezone.utc), w.main, e.head))
        return None
    integrate.log(q.logpath, {"event": "alone", "ready": len(offer), "pilot": over or "goes on",
                              "why": dict(f.left) if isinstance(f, Form) else {}, "documents": papers, "first": {e.pr: e.alone for e in offer.values()}})
    choice = q.choose()
    if choice is None:
        print(f"pilot: none of {q.left} is ready and free of a block", file=sys.stderr)
        return 1
    if isinstance(choice, record.Halt):
        print(f"pilot: stopped: {choice.why}", file=sys.stderr)
        return 1
    outcome, detail = integrate.integrate(q, choice.pr)
    if outcome != "landed":
        print(f"pilot: stopped at PR {choice.pr}: {detail}", file=sys.stderr)
        return 1
    q.left.remove(choice.pr)
    return None


def ready_now(q: integrate.Queue, number: int) -> datetime | None:
    """`look` says None both of a change that isn't ready and of one that it couldn't read. Here the second is an error."""
    head = str(integrate.gh([f"repos/{q.repo}/pulls/{number}"])["head"]["sha"])
    q.seen.pop(number, None)                     # read again as a whole: the failure may have left a part of it
    ready = q.look_at(number, head).ready
    return None if ready is None else ready.at


def tell(q: integrate.Queue, hub: GitHub, journal: File) -> None:
    """Writes in the changes' records what the landings did that the journal doesn't show as noted. Each entry is looked for
    before it is written, so doing this again after a crash adds nothing. A record that GitHub doesn't take is an
    observation that failed: the landing isn't noted, and the next look writes it."""
    every, lines = journal.every(), journal.read()
    noted = {l.key for l in every if isinstance(l, Noted)}
    for i, l in enumerate(lines):
        if not isinstance(l, batch.Landed) or l.key in noted:
            continue
        before = batch.fold(lines[:i])
        assert before.active is not None
        prs = before.active.candidate.prs
        hub.waiting = q.look()
        at = datetime.fromtimestamp(l.at, timezone.utc)
        for n in prs:
            if n not in q.seen:
                q.load(n, "")
            if not any(isinstance(e, record.Landed) for e in q.seen[n].events):
                q.note(n, record.Landed(at, l.merge))
        # Only what landed went ahead of anything: a part of a batch may hold nobody younger. And a change that became ready
        # anew since the batch was formed was not passed in this wait.
        formed = next(x for x in reversed(lines[:i]) if isinstance(x, batch.Formed))
        order = next(x for x in reversed(every[:every.index(l)]) if isinstance(x, Order))
        youngest = max(order.prs.index(n) for n in prs)
        since = {w.pr: (w.ready or ready_now(q, w.pr)) for w in hub.waiting if w.pr in formed.passed}
        passed = [n for n in formed.passed if (k := order.prs.index(n)) < youngest and (at_ := since.get(n)) is not None and at_.timestamp() == order.ready[k]]
        for n in passed:
            if not record.overtakes_of(q.seen[n].events):
                q.note(n, record.Overtaken(at, formed.group[0], PASSING))
        for n in (*prs, *passed):
            q.save(n, q.seen[n].events)
        if unsaved := [n for n in (*prs, *passed) if q.seen[n].events != q.seen[n].saved]:
            raise integrate.ApiError(f"the records of {names(unsaved)} aren't written")
        integrate.log(q.logpath, {"event": "landed", "pr": prs[0], "batch": list(prs), "merge": l.merge})
        journal.write(Noted(time.time(), l.key))


def report(done: Sequence[Measured]) -> str:
    out = ["| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |", "| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |"]
    for m in done:
        def med(xs: tuple[float, ...]) -> str:
            return f"{statistics.median(xs) / 60:.0f}" if xs else "-"
        out.append(f"| {names(m.prs)}{' (red)' if m.red else ''} | {datetime.fromtimestamp(m.at, timezone.utc):%d %b %H:%M} | {med(m.seconds)} | "
                   f"{med(m.alone)} | {'-' if m.oldest is None else f'{m.oldest / 60:.0f}'} | {m.tests} | {m.whole / 60:.0f}, {m.serial / 60:.0f} | {'-' if m.each is None else f'{m.each:.0f}'} |")
    return "\n".join([*out, "", f"{len(done)} batches. " + (f"No more are made: {why}." if (why := ended(done)) else "It goes on.")])


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--journal", required=True, type=Path)
    ap.add_argument("--log", default=None)
    ap.add_argument("--poll", type=float, default=30.0)
    ap.add_argument("--ahead", action="append", default=[], type=integrate.pr_and_text, metavar="PR:REASON")
    ap.add_argument("--blocked", action="append", default=[], type=integrate.pr_and_blocker, metavar="PR:BY")
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("prs", nargs="*", type=int)
    args = ap.parse_args(argv)
    journal = File(args.journal)
    if args.report:
        print(report(measured(journal)))
        return 0
    if args.resume:
        journal.write(batch.Resumed(time.time()))
        return 0
    if not args.prs or len(set(args.prs)) != len(args.prs):
        print("pilot: name each change once", file=sys.stderr)
        return 2
    return run(integrate.Queue(args.repo, False, args.log, args.poll, dict(args.ahead), dict(args.blocked), shadow=True), args.prs, journal)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
