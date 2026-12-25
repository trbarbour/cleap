#!/usr/bin/env python3
"""Stage timing of landed pull requests, from GitHub's API (step I7.1, doc/TASK-I7.md K1, K2).

For each landed pull request it computes: opened; ready (I11 K1), the event that `scripts/integrate.py` wrote in the
change's integration record, or, marked `(r)`, the same rule (`ready_event` in scripts/integration_record.py) on what
GitHub shows today; selection (the later of readiness and the previous landing); the refresh (the first merge of `main`
pushed after selection) and its run; merge. Each wait gets one cause from a fixed list (K1 of step I7); a wait for
`main`'s run is counted only when the queue recorded one (I11 K2). Per round it prints the medians and slowest stages,
the ready queue's length, landings per busy hour, runner minutes per landing (a superseded head's runs apart, and of
these the ones on heads that no review or check refers to), the last gate that applied (`all green`, the memo
comparison, the review) and the time from it to the merge (I10 K3), the two figures of N3 (doc/integration/PLAN.md),
the longest wait, the overtakes, both clocks, from the first readiness and from the latest (I12 L11), the wait for
a planned prerequisite apart (L10), and for each early build what it cost and saved, signed, with three rates (I12 L7, L8),
beside the ordinary builds of the same tree (I13 Q8). A last table has every landing between the first and the last given
(I13 Q9): one that conflicted, or landed alone, is in it whether it is in the list or not. Before it, for each landing's
own build, the seconds of work and the speed of its machine beside the clock (I23 Y5, Y6; scripts/build_work.py).

Usage:
    scripts/merge-log.py [--repo OWNER/NAME] [--hold PR:START:END ...] [--pair COMMIT:RUN[:ATTEMPT] ...] PR [PR ...]
    scripts/merge-log.py --self-test

The pull requests are given in landing order. Times are UTC. A hold (Tim's) is given as
`PR:YYYY-MM-DDTHH:MM:SSZ:YYYY-MM-DDTHH:MM:SSZ` and its overlap with any wait is counted as "held".
A pair is an early build made by hand, by its commit, and the pull request's run that it was made for; it is marked so.
Needs `gh` with read access, run inside a clone of the repository (it fetches `refs/pull/N/head` to
classify each refresh with `git merge-tree`). Prints Markdown on stdout. Exit 2 on bad arguments.
"""
from __future__ import annotations

import argparse
import functools
import json
import statistics
import re
import subprocess
import sys
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field, replace
from datetime import datetime, timedelta, timezone
from typing import Any, Final, Literal

import build_work     # the seconds of work in a build job's log, and the speed of its machine (I23 Y5)
import early_docs     # how a run says that an early build's tree differs in documents
import early_build    # what a build job says of an early build (I12 L7)
import main_checks    # `main`'s own run on a landed commit (I12 L1)
import integration_record as record   # the events that integrate.py wrote, and the rule of readiness (I11 K1)
from integration_record import Receipt
from integrate import (MEMO_CHECK, REQUIRED_CHECK, REVIEW_KEPT, codex_receipts, frozen_and_after, in_this_repository,
                       load_record, memo_paths, memo_touched, merge_kind, readiness)   # one reader of each

CAUSES: Final = (
    "before readiness",
    "waiting for a prerequisite",
    "waiting for the front",
    "waiting for main's run",
    "idle before the refresh",
    "conflict resolution",
    "refresh run queued",
    "refresh run",
    "a gate other than the build",
    "idle after the last gate",
    "held",
)

BUILD_CHECK: Final = "build"
CI_WORKFLOW: Final = "CI"


def gh_json(path: str) -> Any:
    """One `gh api` GET; the parsed JSON."""
    out = subprocess.run(["gh", "api", path], capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise RuntimeError(f"gh api {path}: {out.stderr.strip()}")
    return json.loads(out.stdout)


def gh_pages(path: str, key: str | None = None) -> list[Any]:
    """Every page of a list endpoint (`per_page=100&page=N`; `--paginate` can stop early)."""
    items: list[Any] = []
    page = 1
    sep = "&" if "?" in path else "?"
    while True:
        data = gh_json(f"{path}{sep}per_page=100&page={page}")
        batch = data[key] if key is not None else data
        assert isinstance(batch, list)
        items.extend(batch)
        if len(batch) < 100:
            return items
        page += 1


def ts(s: str | None) -> datetime | None:
    return None if s is None else datetime.fromisoformat(s.replace("Z", "+00:00"))


def need(t: datetime | None, what: str) -> datetime:
    if t is None:
        raise RuntimeError(f"missing time: {what}")
    return t


def minutes(d: timedelta) -> float:
    return d.total_seconds() / 60.0


def hm(t: datetime | None) -> str:
    return "-" if t is None else t.strftime("%H:%M")


@dataclass(frozen=True)
class Run:
    run_id: int
    head: str
    event: str
    queued: datetime
    started: datetime
    ended: datetime
    conclusion: str | None

    @property
    def wall(self) -> float:
        return minutes(self.ended - self.started)


@dataclass(frozen=True)
class Check:
    name: str
    started: datetime | None
    completed: datetime | None
    conclusion: str | None


@dataclass
class Stage:
    cause: str
    start: datetime
    end: datetime

    @property
    def length(self) -> float:
        return max(0.0, minutes(self.end - self.start))


@dataclass
class Landing:
    number: int
    title: str
    opened: datetime
    merged: datetime
    frozen: str
    frozen_pushed: datetime
    approved: datetime
    selected: datetime
    refresh: str | None
    refresh_pushed: datetime | None
    refresh_kind: str
    landing_run: Run | None
    last_check: datetime | None
    runner_minutes: float           # the runs on the landing head
    superseded_minutes: float       # the runs on every other head of the change (I10 K3: counted apart)
    last_gate: tuple[str, datetime] | None   # the last applicable gate and when it passed (I10 K3)
    stages: list[Stage] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    recorded: bool = False          # the readiness is the event that integrate.py wrote, not a reconstruction (K1)
    unused_minutes: float = 0.0     # of `superseded_minutes`, those on heads that nothing refers to (I11 K2)
    events: tuple[record.Event, ...] = ()
    mended: bool = False            # a merge of `main` on it was resolved or edited by hand

    @property
    def open_to_landing(self) -> float:
        return minutes(self.merged - self.opened)

    @property
    def approval_to_landing(self) -> float:
        return minutes(self.merged - self.approved)

    @property
    def first_to_landing(self) -> float:
        """L11: from the first readiness, which an edit since may have replaced (recorded changes only)."""
        first = record.first_ready(self.events)
        return self.approval_to_landing if first is None else minutes(self.merged - min(first.at, self.approved))

    @property
    def prerequisite(self) -> float:
        return sum(s.length for s in self.stages if s.cause == "waiting for a prerequisite")

    @property
    def gate_to_landing(self) -> float:
        """From the last applicable gate to the merge; negative when a gate passed only after the merge."""
        return 0.0 if self.last_gate is None else minutes(self.merged - self.last_gate[1])


def is_refresh(commit: dict[str, Any]) -> bool:
    """A merge of `main` into the branch (two parents, the usual message)."""
    msg: str = commit["commit"]["message"]
    return len(commit["parents"]) == 2 and ("origin/main" in msg or "branch 'main'" in msg
                                             or "into main" not in msg and "main" in msg.split("\n")[0])


def fetch_pr(number: int) -> None:
    """Make the pull request's commits available to the local repository (for `merge_kind`)."""
    subprocess.run(["git", "fetch", "-q", "origin", f"refs/pull/{number}/head"],
                   capture_output=True, text=True, check=True)


def runner_minutes_of(repo: str, run_id: int) -> float:
    """Runner time of a run: the sum of its jobs' durations (with parallel jobs, more than the run's wall)."""
    total = 0.0
    for j in gh_pages(f"repos/{repo}/actions/runs/{run_id}/jobs", "jobs"):
        a, b = ts(j.get("started_at")), ts(j.get("completed_at"))
        if a is not None and b is not None and b > a:
            total += minutes(b - a)
    return total


def ci_runs(repo: str, sha: str) -> list[Run]:
    runs = gh_json(f"repos/{repo}/actions/runs?head_sha={sha}&per_page=100")["workflow_runs"]
    out: list[Run] = []
    for r in runs:
        if r["name"] != CI_WORKFLOW:
            continue
        out.append(Run(r["id"], sha, r["event"], need(ts(r["created_at"]), "run created"),
                       need(ts(r["run_started_at"]), "run started"), need(ts(r["updated_at"]), "run updated"),
                       r["conclusion"]))
    return sorted(out, key=lambda r: r.queued)


def checks(repo: str, sha: str) -> list[Check]:
    data = gh_json(f"repos/{repo}/commits/{sha}/check-runs?per_page=100")["check_runs"]
    return [Check(c["name"], ts(c["started_at"]), ts(c["completed_at"]), c["conclusion"]) for c in data]


def all_checks_done(cs: list[Check]) -> datetime | None:
    """When every check on a head had completed successfully (None if one hasn't, or failed)."""
    if not cs or any(c.completed is None or c.conclusion not in ("success", "skipped", "neutral") for c in cs):
        return None
    return max(need(c.completed, c.name) for c in cs)


def last_gate(all_green: datetime | None, memo: datetime | None, review: datetime | None) -> tuple[str, datetime] | None:
    """I10 K3: the gate that passed last among those that applied (None: it did not apply, or never passed)."""
    gates = [(n, t) for n, t in (("all green", all_green), ("memo comparison", memo), ("review", review)) if t is not None]
    return max(gates, key=lambda g: g[1]) if gates else None


def passed_at(cs: list[Check], name: str) -> datetime | None:
    """When the check `name` last passed on a head; None when it did not run there or did not pass."""
    return max((c.completed for c in cs if c.name == name and c.conclusion == "success" and c.completed is not None),
               default=None)


def paint(t0: datetime, t1: datetime, layers: list[tuple[str, list[tuple[datetime, datetime]]]],
          rest: str) -> list[Stage]:
    """[t0, t1] cut at every boundary; each piece gets the first layer whose spans cover it, else `rest`."""
    cuts = sorted({t0, t1} | {x for _, spans in layers for a, b in spans for x in (a, b) if t0 < x < t1})
    out: list[Stage] = []
    for a, b in zip(cuts, cuts[1:]):
        mid = a + (b - a) / 2
        cause = next((c for c, spans in layers if any(s0 <= mid < s1 for s0, s1 in spans)), rest)
        if out and out[-1].cause == cause and out[-1].end == a:
            out[-1] = Stage(cause, out[-1].start, b)
        else:
            out.append(Stage(cause, a, b))
    return out


def split_holds(stage: Stage, holds: list[tuple[datetime, datetime]]) -> list[Stage]:
    """A stage with each hold's overlap cut out as a "held" stage (holds don't overlap each other)."""
    pieces: list[Stage] = []
    cur = stage.start
    for h0, h1 in sorted(holds):
        if h1 <= cur or h0 >= stage.end:
            continue
        if h0 > cur:
            pieces.append(Stage(stage.cause, cur, h0))
        pieces.append(Stage("held", max(cur, h0), min(stage.end, h1)))
        cur = min(stage.end, h1)
    if cur < stage.end:
        pieces.append(Stage(stage.cause, cur, stage.end))
    return pieces


@dataclass(frozen=True)
class Timeline:
    approved: datetime
    selected: datetime
    refresh: str | None
    refresh_pushed: datetime | None
    refresh_kind: str
    stages: list[Stage]
    notes: list[str]


def timeline(opened: datetime, merged: datetime, ready: datetime | None, done_head: datetime | None,
             receipts: list[Receipt], prev_landing: datetime | None,
             refreshes: list[tuple[str, datetime, str, tuple[datetime, datetime] | None]], lrun: Run | None,
             main_waits: list[tuple[datetime, datetime]], holds: list[tuple[datetime, datetime]],
             plans: list[tuple[datetime, datetime]] | None = None) -> Timeline:
    """The pure part: approval, selection, the refresh, and each wait's cause, from what the API and the record gave.
    `ready`: K1's readiness (None: never, before the merge). `done_head`: when every check on the landing head had
    completed green (None: never). `main_waits`: when the queue waited for `main`'s run, by its record (K2). `plans`: when the
    change waited for another one that was to land first (I12 L10). `refreshes`: each merge of main as (sha, pushed, kind, the start and end of
    its pull request run), in push order."""
    notes: list[str] = []
    if ready is None:
        notes.append("never ready before its merge by K1's rule; readiness taken as the merge")
    approved = merged if ready is None else min(ready, merged)
    # A change that waits for a planned prerequisite can't be selected before that one closed (I12 L10).
    freed = [end for _, end in plans or [] if approved < end < merged]
    selected = max([approved, *freed, *([prev_landing] if prev_landing is not None else [])])

    # The refresh: the first merge of main pushed at or after selection (else the last one).
    refresh: str | None = None
    refresh_pushed: datetime | None = None
    kind = "none"
    for sha, pushed, k, _ in refreshes:
        refresh, refresh_pushed, kind = sha, pushed, k
        if pushed >= selected:
            break
    if refresh_pushed is not None and refresh_pushed < selected:
        notes.append(f"refreshed ({kind}) at {hm(refresh_pushed)}, before its selection at {hm(selected)}")

    raw: list[Stage] = [Stage("before readiness", opened, approved),
                        *paint(approved, selected, [("waiting for a prerequisite", plans or [])], "waiting for the front")]
    t = selected
    after = [r for r in refreshes if r[1] > t]
    if after and lrun is not None and lrun.head == after[-1][0]:
        if len(after) > 1:
            notes.append(f"{len(after)} refreshes after selection (main moved during integration)")
        prev_run: tuple[datetime, datetime] | None = None
        for sha, pushed, k, run in after:
            if k in REVIEW_KEPT:
                # On the actual intervals of [t, pushed]: the queue waiting for main's run, else the superseded
                # refresh's own run, else idle (so holds, applied later, cut the right cause).
                raw.extend(paint(t, pushed, [("waiting for main's run", main_waits),
                                             ("refresh run", [prev_run] if prev_run is not None else [])],
                                 "idle before the refresh"))
            else:
                # The change's thread resolved a conflict (or edited the merge): that work, not main's
                # run, is what the wait was for.
                raw.append(Stage("conflict resolution", t, pushed))
            t, prev_run = pushed, run
    if lrun is not None and t < lrun.ended <= merged:   # a landing run that ended before selection: no wait
        if lrun.queued > t:
            raw.append(Stage("idle before the refresh", t, lrun.queued))
            t = lrun.queued
        raw.append(Stage("refresh run queued", t, max(t, lrun.started)))
        raw.append(Stage("refresh run", max(t, lrun.started), lrun.ended))
        t = lrun.ended
    gate = done_head
    if kind != "none" and kind not in REVIEW_KEPT and refresh_pushed is not None:
        # K11: a refresh with a conflict or an edit needs a new clean review.
        again = [r.at for r in receipts if r.clean and r.at >= refresh_pushed]
        if again:
            gate = max(gate, again[0]) if gate is not None else again[0]
        else:
            notes.append(f"refresh was {kind} and no clean Codex receipt followed it")
    if gate is not None and gate > t and gate <= merged:
        raw.append(Stage("a gate other than the build", t, gate))
        t = gate
    raw.append(Stage("idle after the last gate", t, merged))
    stages = [p for s in raw if s.end > s.start for p in split_holds(s, holds)]
    # K2: a time at the front can't exceed approval to landing; stages tile [opened, merged] exactly.
    assert selected >= approved and merged - selected <= merged - approved
    assert abs(sum((s.end - s.start for s in stages), timedelta(0)) - (merged - opened)) < timedelta(seconds=1), \
        "the stages do not tile the time from opening to landing"
    return Timeline(approved, selected, refresh, refresh_pushed, kind, stages, notes)


def landing(repo: str, number: int, prev_landing: datetime | None,
            holds: list[tuple[datetime, datetime]]) -> Landing:
    pr = gh_json(f"repos/{repo}/pulls/{number}")
    if not pr.get("merged_at"):
        raise RuntimeError(f"PR {number} has not landed")
    opened, merged = need(ts(pr["created_at"]), "created"), need(ts(pr["merged_at"]), "merged")
    commits = gh_pages(f"repos/{repo}/pulls/{number}/commits")
    fetch_pr(number)
    own = [c for c in commits if not is_refresh(c)]
    if not own:
        raise RuntimeError(f"PR {number}: no commit of its own")
    frozen = own[-1]["sha"]
    runs_by_sha = {c["sha"]: ci_runs(repo, c["sha"]) for c in commits}
    frozen_runs = runs_by_sha[frozen]
    frozen_pushed = frozen_runs[0].queued if frozen_runs else need(
        ts(own[-1]["commit"]["committer"]["date"]), "commit date")
    head = pr["head"]["sha"]
    trusted = in_this_repository(repo, pr)
    refreshes: list[tuple[str, datetime, str, tuple[datetime, datetime] | None]] = []
    for c in commits:
        if is_refresh(c):
            rs = runs_by_sha[c["sha"]]
            pushed = rs[0].queued if rs else need(ts(c["commit"]["committer"]["date"]), "commit date")
            prs = [r for r in rs if r.event == "pull_request"]
            span = (prs[-1].started, prs[-1].ended) if prs else None
            refreshes.append((c["sha"], pushed, merge_kind(c["sha"], [p["sha"] for p in c["parents"]], trusted), span))
    landing_runs = [r for r in runs_by_sha.get(head, []) if r.event == "pull_request"]
    lrun = landing_runs[-1] if landing_runs else None
    head_checks = checks(repo, head)
    last_check = all_checks_done(head_checks)
    receipts = codex_receipts(repo, number)
    # The gates that applied (I10 K3). The review's and the memo comparison's are of the last commit that is not a
    # refresh keeping them (integrate.py: `frozen_and_after`, `advisory_checks`), the comparison's of the landing
    # head again when a refresh brought a change to its paths.
    kinds = {sha: k for sha, _, k, _ in refreshes}
    first = max(i for i, c in enumerate(commits) if kinds.get(c["sha"], "edited") not in REVIEW_KEPT)
    counts = [c["sha"] for c in commits[first:]]
    memo = passed_at(checks(repo, counts[0]), MEMO_CHECK)
    if counts[0] != head:
        brought = gh_json(f"repos/{repo}/compare/{counts[0]}...{head}").get("files", [])
        if memo is None or memo_touched([str(f["filename"]) for f in brought], memo_paths()):
            memo = passed_at(head_checks, MEMO_CHECK)
    review = record.clean_since(receipts, counts, merged)
    gate = last_gate(passed_at(head_checks, REQUIRED_CHECK) or passed_at(head_checks, BUILD_CHECK), memo,
                     None if review is None else review.at)
    # K1: the event that integrate.py wrote; else the same rule on what GitHub shows today, and marked.
    segment = frozen_and_after(repo, number)
    _, events = load_record(repo, number)
    written = record.ready_of(events, segment)
    ready = written or readiness(repo, number, segment, trusted, until=merged)
    waits = [(e.at, e.until) for e in events if isinstance(e, record.MainWait)]
    tl = timeline(opened, merged, None if ready is None else ready.at, last_check, receipts, prev_landing, refreshes,
                  lrun, waits, holds, record.plan_spans(events, merged))
    minutes_on = {sha: sum(runner_minutes_of(repo, r.run_id) for r in rs) for sha, rs in runs_by_sha.items()}
    runner = minutes_on.get(head, 0.0)
    unused = sum(m for sha, m in minutes_on.items() if sha != head and not record.head_was_used(sha, segment, receipts, events))
    return Landing(number, pr["title"], opened, merged, frozen, frozen_pushed, tl.approved, tl.selected,
                   tl.refresh, tl.refresh_pushed, tl.refresh_kind, lrun, last_check, runner,
                   sum(minutes_on.values()) - runner, gate, tl.stages, tl.notes, written is not None, unused, events, any(k not in REVIEW_KEPT for k in kinds.values()))


@dataclass(frozen=True)
class Age:
    """A landing as the order sees it: when it was ready, selected and merged."""
    pr: int
    ready: datetime
    selected: datetime
    merged: datetime


def overtakes(ages: list[Age]) -> dict[int, list[int]]:
    """For each change, the changes that went before it though it was ready first: `b` overtook `a` when `b` landed
    first and `a` was older and already ready when `b` was selected. For a change with no record: a block isn't known."""
    return {a.pr: [b.pr for b in ages if b.merged < a.merged and a.ready < b.ready and a.ready <= b.selected] for a in ages}


def median(xs: list[float]) -> float:
    return statistics.median(xs) if xs else 0.0


def report(ls: list[Landing]) -> str:
    # A recorded change: what the queue wrote, which knows of blocks. Else reckoned from the times.
    over = overtakes([Age(x.number, x.approved, x.selected, x.merged) for x in ls])
    over.update({x.number: [e.by for e in record.overtakes_of(x.events)] for x in ls if x.recorded})
    head = ["PR", "opened", "ready", "selected", "refresh", "landed", "first ready to landing", "ready to landing", "overtaken by",
            "last gate", "last gate to landing", *CAUSES, "runner min", "superseded runs min", "of them unused", "landing run"]
    lines = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for x in ls:
        per = {c: sum(s.length for s in x.stages if s.cause == c) for c in CAUSES}
        lr = "-" if x.landing_run is None else f"{x.landing_run.run_id} ({x.landing_run.wall:.0f} min)"
        lines.append(f"| {x.number} | {hm(x.opened)} | {hm(x.approved)}{'' if x.recorded else ' (r)'} | {hm(x.selected)} | "
                     f"{hm(x.refresh_pushed)} ({x.refresh_kind}) | {hm(x.merged)} | {x.first_to_landing:.0f} | {x.approval_to_landing:.0f} | {' '.join(map(str, over[x.number])) or '-'} | "
                     + ("- | - | " if x.last_gate is None else f"{x.last_gate[0]} | {x.gate_to_landing:.1f} | ")
                     + " | ".join(f"{per[c]:.0f}" for c in CAUSES) + f" | {x.runner_minutes:.0f} | {x.superseded_minutes:.0f} | {x.unused_minutes:.0f} | {lr} |")
    a2l = [x.approval_to_landing for x in ls]
    g2l = [x.gate_to_landing for x in ls if x.last_gate is not None]
    lines.append("")
    lines.append(f"Landings: {len(ls)} (targets N3: median 15, nine in ten within 45).")
    for what, xs in (("the first readiness", [x.first_to_landing for x in ls]), ("the latest readiness", a2l),
                     ("the latest readiness (the wait for a planned prerequisite left out)", [x.approval_to_landing - x.prerequisite for x in ls])):
        lines.append(f"- from {what} to landing: median {median(xs):.1f} min, longest {max(xs, default=0):.0f}, within 45 minutes "
                     f"{sum(1 for v in xs if v <= 45)} of {len(xs)}")
    lines.append(f"- overtakes: {sum(map(len, over.values()))}, most of one change {max(map(len, over.values()), default=0)}")
    guessed = [str(x.number) for x in ls if not x.recorded]
    if guessed:
        lines.append(f"- (r): readiness reconstructed from GitHub, with no recorded event: {', '.join(guessed)}; for these "
                     "a wait for main's run is not known and counts as idle")
    for x in ls:
        lines.extend(f"- PR {x.number}: overtaken by {e.by}: {e.reason or 'UNEXPLAINED'}"
                     for e in record.overtakes_of(x.events))
        lines.extend(f"- PR {x.number}: blocked {hm(e.at)} by {e.by}" for e in x.events if isinstance(e, record.Blocked))
        lines.extend(f"- PR {x.number}: unblocked {hm(e.at)}" for e in x.events if isinstance(e, record.Unblocked))
        lines.extend(f"- PR {x.number}: registered {hm(e.at)} to land after {e.on}" for e in x.events if isinstance(e, record.Planned))
        lines.extend(f"- PR {x.number}: {e.on} was closed {hm(e.at)}" for e in x.events if isinstance(e, record.PlanEnded))
    names = [x.last_gate[0] for x in ls if x.last_gate is not None]
    lines.append(f"- last gate to landing: median {median(g2l):.1f} min, slowest {max(g2l, default=0):.1f}; the last gate was "
                 + ", ".join(f"{n} {names.count(n)} times" for n in sorted(set(names))))
    for c in CAUSES:
        vs = [sum(s.length for s in x.stages if s.cause == c) for x in ls]
        if any(vs):
            lines.append(f"- {c}: median {median(vs):.1f} min, slowest {max(vs):.0f}")
    # The ready queue: changes ready and not landed, sampled at each approval and landing.
    events = sorted([(x.approved, 1) for x in ls] + [(x.merged, -1) for x in ls])
    q, peak, busy = 0, 0, timedelta(0)
    last: datetime | None = None
    for t, d in events:
        if last is not None and q > 0:
            busy += t - last
        q += d
        peak = max(peak, q)
        last = t
    hours = busy.total_seconds() / 3600.0
    lines.append(f"- ready queue: at most {peak}; busy {hours:.1f} h; landings per busy hour "
                 f"{(len(ls) / hours) if hours > 0 else 0:.2f}")
    lines.append(f"- runner minutes per landing (the jobs' durations): on the landing head, median "
                 f"{median([x.runner_minutes for x in ls]):.0f}; on superseded heads, median "
                 f"{median([x.superseded_minutes for x in ls]):.0f}, slowest {max((x.superseded_minutes for x in ls), default=0):.0f}; of these on heads "
                 f"that no review and no check refers to, {sum(x.unused_minutes for x in ls):.0f} in all")
    for x in ls:
        for n in x.notes:
            lines.append(f"- PR {x.number}: {n}")
    return "\n".join(lines)


def alone(x: Landing, every: list[Landing]) -> bool:
    """No other change was ready while this one was."""
    return all(y.number == x.number or y.merged <= x.approved or y.approved >= x.merged for y in every)


def every_landing(every: list[Landing], series: list[int]) -> list[str]:
    """I13 Q9: all landings of the time, beside the series that is compared with earlier rounds."""
    def what(x: Landing) -> str:
        said = [t for t, c in (("conflict", x.mended), ("alone", alone(x, every)), ("not in the series", x.number not in series)) if c]
        return ", ".join(said) or "-"
    lines = ["", "| every landing | opened | landed | opening to landing | first ready to landing | |", "|" + "---|" * 6]
    lines += [f"| {x.number} | {hm(x.opened)} | {hm(x.merged)} | {x.open_to_landing:.0f} | {x.first_to_landing:.0f} | {what(x)} |" for x in every]
    lines.append("")
    for name, xs in (("Every landing", every), ("The series", [x for x in every if x.number in series])):
        for clock, vs in (("opening", [x.open_to_landing for x in xs]), ("the first readiness", [x.first_to_landing for x in xs])):
            lines.append(f"- {name} ({len(xs)}), from {clock} to landing: median {median(vs):.1f} min, longest {max(vs, default=0):.0f}"
                         + (f", within 45 minutes {sum(v <= 45 for v in vs)} of {len(vs)}" if clock != "opening" else ""))
    return lines


def landed_between(first: str, last: str) -> list[int]:
    """The pull requests that landed on `main` from the merge `first` to the merge `last`, in order."""
    subprocess.run(["git", "fetch", "-q", "origin", "main"], capture_output=True, check=True)
    out = subprocess.run(["git", "log", "--first-parent", "--reverse", "--format=%x01%H%x09%s%n%b", f"{first}^1..{last}"], capture_output=True,
                         text=True, check=True).stdout
    return landed_in([(text[:40], text[41:]) for text in out.split("\x01")[1:]])


def landed_in(commits: Iterable[tuple[str, str]], members_of: Callable[[str, str], tuple[int, ...]] = main_checks.members_of) -> list[int]:
    """The pull requests that these commits of `main` landed. A batch (scripts/batch_pilot.py) stands for its members."""
    out: list[int] = []
    for commit, text in commits:
        m = re.match(r"Merge pull request #(\d+) ", text)
        out += members_of(commit, text) or ([] if m is None else [int(m.group(1))])
    return out


# ---------------------------------------------------------------------------------------------------------------
# I12.3: what the early builds cost and saved (L7 to L9).

LOOKUP_MIN: Final = 0.1      # asking GitHub for an early build, where no line of the job says how long it took
FETCH_MIN: Final = 1.0       # fetching and unpacking a store, likewise (the replay of brief I11)
WAIT_CAP_MIN: Final = 10.0   # how long a run waited for an early build between CB3 and step I12
ENOUGH_PAIRS: Final = 10     # L9

Fate = Literal["used", "red", "late", "unused"]


@dataclass(frozen=True)
class Pair:
    """An early build and the run that it was meant for."""
    pr: int
    front: int
    by_hand: bool
    exact: bool                    # the run tested the very tree that was built early
    early_ended: datetime | None   # None: it never finished
    early_ok: bool
    early_build_s: float           # its own compilation: the ordinary build of the same tree from the same stores
    early_minutes: float           # its runner minutes
    early_compiled: int
    start: datetime                # the run's build job
    end: datetime
    told: early_build.Told | None  # what that job said of the race; None before step I12
    verdict_min: float | None = None   # from the run's start to its `all green`
    main_state: str = "-"          # `main`'s own run on the landed commit
    main_minutes: float = 0.0
    main_build_s: float | None = None  # `main`'s own build of the landed commit, and what it compiled
    main_compiled: int = 0
    early_runs: frozenset[int] = frozenset()   # the workflow runs that built it early

    @property
    def fits(self) -> bool:
        """The run could take it: it is of the very tree, or the job said that only documents differ (CB3)."""
        return self.exact or (self.told is not None and early_docs.DOCUMENTATION_ONLY in self.told.fetch.why)

    @property
    def like(self) -> list[float]:
        """Q8: how long the ordinary builds took that compiled what this one would have: of the very tree, from the caches
        that hold what landed before (the early build itself; `main`'s own, where it compiled about as much)."""
        if not self.fits or not self.early_ok or self.early_compiled == 0:
            return []
        near = self.main_build_s is not None and abs(self.main_compiled - self.early_compiled) <= 0.1 * self.early_compiled
        return [self.early_build_s] + ([self.main_build_s] if near and self.main_build_s is not None else [])

    @property
    def fate(self) -> Fate:
        """`late`: its store wasn't complete before the run's own build had ended. `unused`: it was, and wasn't taken."""
        if self.told is not None and self.told.outcome == "used":
            return "used"
        if self.early_ended is not None and not self.early_ok:
            return "red"
        if self.early_ended is None or self.early_ended >= self.end or (self.told is not None and self.told.outcome == "late"):
            return "late"
        return "unused"

    @property
    def there(self) -> bool:
        """L8: a finished store was to be had while the run could still use it."""
        return self.fits and self.early_ok and self.early_ended is not None and self.early_ended < self.end


def saving(p: Pair) -> float:
    """L7: the minutes by which the run's build ended earlier than an ordinary one would have; negative for a loss.
      - Used: the ordinary build was never run to its end. The early build's own compilation stands for it, on another
        machine, which may be slower by half; so where the ordinary build had got somewhere, its own pace stands for it
        if that gives less (323, 22 December: 187 of 199 modules in 522 s, where the early build took 778 s for all).
      - Not used: a loss, of at most the time in which something was looked up, fetched or unpacked beside the build.
      - No line of the job (before step I12): what the race would have given, from the recorded times."""
    if p.told is not None:
        f = p.told.fetch
        if p.told.outcome == "used":
            ordinary = p.early_build_s
            if 0 < p.told.built_first <= p.early_compiled:
                ordinary = min(ordinary, p.told.first_s * p.early_compiled / p.told.built_first)
            return (ordinary - p.told.first_s - p.told.second_s) / 60
        fetching = f.run is not None and f.unpack_s is None and not f.failed and (f.lookup_s is not None and p.there)
        beside = p.told.first_s if fetching else sum(x for x in (f.lookup_s, f.fetch_s, f.unpack_s) if x is not None)
        return -min(p.told.first_s, beside) / 60
    if not p.there:
        return -LOOKUP_MIN
    assert p.early_ended is not None
    left = minutes(p.end - max(p.start, p.early_ended))
    return left - FETCH_MIN if left > FETCH_MIN else -left


def saving_if_waited(p: Pair) -> float:
    """The same under the rule before step I12: the run waited for an early build that was still going, and then built."""
    ended = p.early_ended
    waited = max(0.0, min(WAIT_CAP_MIN, WAIT_CAP_MIN if ended is None else minutes(ended - p.start)))
    if not p.exact or (ended is not None and ended <= p.start and not p.early_ok):
        return -LOOKUP_MIN
    if not p.early_ok or ended is None or minutes(ended - p.start) > WAIT_CAP_MIN:
        return -waited - LOOKUP_MIN
    return minutes(p.end - p.start) - waited - FETCH_MIN


def serving(pairs: list[Pair]) -> tuple[Pair, list[Pair]]:
    """Of the early builds made for one run, the one that counts. The job's own line names the one that it took or tried;
    without a name, it is the newest whose store was to be had, as store-artifact.py chooses, else the last made. The
    others served no run: their cost counts, a saving or a loss doesn't (359, 23 December: the queue was started again
    and built the same tree a second time). `pairs`: in the order they were made, each with what the same job told."""
    assert pairs, "no early build"

    def rank(i: int) -> tuple[bool, bool, int]:
        p = pairs[i]
        return p.told is not None and p.told.fetch.run in p.early_runs, p.there, i
    chosen = max(range(len(pairs)), key=rank)
    return pairs[chosen], pairs[:chosen] + pairs[chosen + 1:]


def pair_report(pairs: list[Pair], strays: list[float]) -> list[str]:
    """The table, L8's three rates and L9's count. `strays`: the runner minutes of each early build that no
    run came for (its change was not refreshed after it, or that run had no build)."""
    if not pairs:
        return ["", f"Early builds: none with a run to serve; {len(strays)} without one, for {sum(strays):.0f} runner minutes."] if strays else []

    def s(x: float | None) -> str:
        return "-" if x is None else f"{x:.0f}"
    rows: list[str] = []
    for p in pairs:
        f = early_build.Fetch() if p.told is None else p.told.fetch
        why = "" if p.told is None or p.told.outcome == "used" else p.told.fetch.why
        made = (f"{p.early_compiled}" + ("" if p.told is None else f" / {p.told.built_first} / {p.told.built_second}"))
        rows.append(f"| {p.pr}{' (by hand)' if p.by_hand else ''} | {p.front} | {'yes' if p.exact else 'but for documents' if p.fits else 'no'} | {p.fate}{': ' + why if why else ''} | "
                    f"{s(f.lookup_s)} / {s(f.wait_s)} / {s(f.fetch_s)} / {s(f.unpack_s)} | {made} | {minutes(p.end - p.start):.1f} | "
                    f"{s(p.verdict_min)} | {p.early_minutes:.0f} | {p.main_state}, {p.main_minutes:.0f} | "
                    f"{s(None if p.told is None else p.told.whole_s)} | {', '.join(s(x) for x in p.like) or '-'} | "
                    f"{saving(p):+.1f}{' (r)' if p.told is None else ''} |")
    good = [p for p in pairs if p.fits]
    replayed = [p for p in pairs if p.told is None]
    fates = [p.fate for p in good]
    lines = ["", "| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / "
             "ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | "
             "start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |", "|" + "---|" * 13, *rows, "",
             f"Early builds: {len(pairs)} with a run to serve, {len(strays)} without one. Predicted exactly: {sum(p.exact for p in pairs)} of {len(pairs)}, and but for documents {sum(not p.exact for p in good)}. "
             f"There when wanted: {sum(p.there for p in good)} of {len(good)}. Used: {fates.count('used')} of {len(good)}.",
             f"Saved, signed, by estimate: {sum(map(saving, pairs)):+.1f} min in all, for {sum(p.early_minutes for p in pairs) + sum(strays):.0f} runner minutes "
             f"of early builds, {sum(strays):.0f} of them for no run."]
    clocked = [(p.told.whole_s, p.like) for p in good if p.told is not None and p.told.whole_s is not None and p.like]
    if clocked:
        lines.append(f"By one clock, against ordinary builds of the same tree on other machines ({len(clocked)} pairs): from "
                     f"{sum(min(like) - w for w, like in clocked) / 60:+.1f} to {sum(max(like) - w for w, like in clocked) / 60:+.1f} min.")
    if replayed:
        lines.append(f"(r): replayed from the recorded times, as the race would have gone; had the run waited for its early build, "
                     f"{sum(map(saving_if_waited, replayed)):+.1f} min on these instead of {sum(map(saving, replayed)):+.1f}.")
    judged = [p.fate for p in good if p.told is not None]
    missing = [k for k in ("red", "late", "unused") if k not in judged]
    lines.append(f"To be judged after {ENOUGH_PAIRS} pairs with the tree as predicted, a red, a late and an unused one among them (L9): "
                 f"{len(judged)} so far" + (f", no {' and no '.join(missing)} one" if missing else "") + "; replays aren't counted.")
    return lines


def told_by(repo: str, job: int) -> early_build.Told | None:
    """The job's own line (its log is gone after a while: None then too)."""
    return next((t for t in map(early_build.parse_line, build_work.log_of(repo, job).splitlines()) if t is not None), None)


def compiled_by(repo: str, job: int) -> int:
    return build_work.log_of(repo, job).count("] Built ")


def tree_of(repo: str, commit: str) -> str:
    return str(gh_json(f"repos/{repo}/git/commits/{commit}")["tree"]["sha"])


def one_build(jobs: list[dict[str, Any]]) -> tuple[float, int] | None:
    """The seconds and the job of one whole build: the newest `Build` step that succeeded, never several added up. `jobs`:
    in the order they ran."""
    done = [(minutes(need(ts(x["completed_at"]), "step") - need(ts(x["started_at"]), "step")) * 60, int(j["id"]))
            for j in jobs for x in j["steps"] if x["name"] == "Build" and x["conclusion"] == "success"]
    return done[-1] if done else None


def pair_of(repo: str, pr: int, front: int, commit: str, run: int, attempt: int | None, by_hand: bool,
            merge: str | None) -> Pair | None:
    """What GitHub shows of the early build of `commit` and of the pull request's run that it was meant for; None when
    that run had no build job (yet)."""
    where = f"repos/{repo}/actions/runs/{run}" + ("" if attempt is None else f"/attempts/{attempt}")
    r = gh_json(where)
    jobs = {j["name"]: j for j in gh_pages(f"{where}/jobs", "jobs")}
    build, green = jobs.get(BUILD_CHECK), jobs.get(REQUIRED_CHECK)
    if build is None or not build["completed_at"] or build["conclusion"] == "skipped":
        return None
    early = gh_json(f"repos/{repo}/actions/runs?head_sha={commit}&event=push&per_page=20")["workflow_runs"]
    ended = max((need(ts(e["updated_at"]), "early build") for e in early
                 if e["status"] == "completed" and e["conclusion"] != "cancelled"), default=None)
    own = one_build([j for e in sorted(early, key=lambda e: int(e["id"])) for j in gh_pages(f"repos/{repo}/actions/runs/{e['id']}/jobs", "jobs")])
    mains = [] if merge is None else [x for x in gh_json(f"repos/{repo}/actions/runs?head_sha={merge}&event=push&per_page=20")["workflow_runs"]
                                      if x["name"] == CI_WORKFLOW]
    state = "-" if merge is None else main_checks.verdict(a for x in mains for a in main_checks.attempts_of(repo, x))[0]
    began = need(ts(r["run_started_at"]), "run")
    main_own = one_build([j for x in sorted(mains, key=lambda x: int(x["id"]))
                          for j in gh_pages(f"repos/{repo}/actions/runs/{x['id']}/jobs", "jobs") if j["name"] == BUILD_CHECK])
    return Pair(pr, front, by_hand, tree_of(repo, r["head_sha"]) == tree_of(repo, commit), ended,
                any(e["conclusion"] == "success" for e in early), 0.0 if own is None else own[0], sum(runner_minutes_of(repo, e["id"]) for e in early),
                0 if own is None else compiled_by(repo, own[1]), need(ts(build["started_at"]), "build"), need(ts(build["completed_at"]), "build"),
                told_by(repo, build["id"]), minutes(need(ts(green["completed_at"]), "verdict") - began) if green and green["completed_at"] else None,
                state, sum(runner_minutes_of(repo, x["id"]) for x in mains), None if main_own is None else main_own[0],
                0 if main_own is None else compiled_by(repo, main_own[1]), frozenset(int(e["id"]) for e in early))


def cost_of(repo: str, commit: str) -> float:
    runs = gh_json(f"repos/{repo}/actions/runs?head_sha={commit}&event=push&per_page=20")["workflow_runs"]
    return sum(runner_minutes_of(repo, r["id"]) for r in runs)


def early_builds(repo: str, ls: list[Landing], by_hand: list[tuple[str, int, int | None]]) -> list[str]:
    """I12.3's table, for the landings' own early builds and for the pairs made by hand."""
    pairs: list[Pair] = []
    strays: list[float] = []
    for x in ls:
        merge = next((e.merge for e in x.events if isinstance(e, record.Landed)), None)
        for_run: dict[int, list[Pair]] = {}   # by the run that they were made for
        for e in x.events:
            if not isinstance(e, record.Shadow):
                continue
            # Later merges of `main` can only follow a refresh: the early build predicts the first one after it.
            after = [r for r in x.events if isinstance(r, record.Refreshed) and r.at >= e.at]
            runs = [r for r in ci_runs(repo, after[0].head) if r.event == "pull_request"] if after else []
            p = pair_of(repo, x.number, e.front, e.commit, runs[-1].run_id, None, False, merge) if runs else None
            if p is None:
                strays.append(cost_of(repo, e.commit))
            else:
                for_run.setdefault(runs[-1].run_id, []).append(p)
        for made in for_run.values():
            p, others = serving(made)
            pairs.append(p)
            strays += [o.early_minutes for o in others]
    for commit, run, attempt in by_hand:
        prs = gh_json(f"repos/{repo}/actions/runs/{run}")["pull_requests"]
        p = pair_of(repo, prs[0]["number"] if prs else 0, 0, commit, run, attempt, True, None)
        if p is None:
            strays.append(cost_of(repo, commit))
        else:
            pairs.append(p)
    return pair_report(pairs, strays)


def build_of(label: str, began: datetime, jobs: list[dict[str, Any]], log: Callable[[int], str]) -> build_work.Build:
    """I23 Y5: what the jobs of a landing's run show of its build. `began`: the start of the run. A build that was skipped,
    as for a change of documents only, has no figures of its own; a log that is gone leaves the clock's."""
    by_name = {str(j["name"]): j for j in jobs if j["completed_at"] and j["conclusion"] != "skipped"}
    build, green = by_name.get(BUILD_CHECK), by_name.get(REQUIRED_CHECK)
    verdict = None if green is None else need(ts(green["completed_at"]), "verdict")
    from_start = None if verdict is None else (verdict - began).total_seconds()
    if build is None:
        return build_work.Build(label, from_start, None, None, None, None)
    start, end = need(ts(build["started_at"]), "build"), need(ts(build["completed_at"]), "build")
    step = one_build([build])
    text = log(int(build["id"]))
    return build_work.Build(label, from_start, (start - began).total_seconds(), None if step is None else step[0],
                            None if verdict is None else (verdict - end).total_seconds(), build_work.parse(text) if text else None)


def work_report(repo: str, ls: list[Landing]) -> list[str]:
    return build_work.table([
        build_of(str(x.number), x.landing_run.started, gh_pages(f"repos/{repo}/actions/runs/{x.landing_run.run_id}/jobs", "jobs"),
                 functools.partial(build_work.log_of, repo))
        for x in ls if x.landing_run is not None])


def self_test() -> int:
    """K2's rules on recorded data: PR 271 (merged before its memo check completed) and PR 267 (a conflicted
    refresh after selection), with times from the API as of 21 December. Readiness itself is tested in
    scripts/integration_record.py."""
    def T(hm_: str, day: int = 20) -> datetime:
        return datetime(2026, 12, day, int(hm_[:2]), int(hm_[3:5]), tzinfo=timezone.utc)

    def causes_of(tl: Timeline) -> dict[str, int]:
        return {c: round(sum(x.length for x in tl.stages if x.cause == c)) for c in {x.cause for x in tl.stages}}
    assert landed_in([("a", "Merge pull request #9 from a/b\n\nA title"), ("b", "Merge pull request #8 from a/batch\n\n2 changes."),
                      ("c", "A direct commit")], lambda commit, text: (5, 7) if commit == "b" else ()) == [9, 5, 7], "a batch stands for its members"
    # 271: never ready before the merge at 23:24; refreshed cleanly at 22:39, landing run 22:39-22:49; previous
    # landing 22:25.
    lrun = Run(1, "8fd6b7f", "pull_request", T("22:39"), T("22:39"), T("22:49"), "success")
    tl = timeline(T("21:02"), T("23:24"), None, T("00:32", 21), [Receipt(T("21:04"), "34fff09768", True)], T("22:25"),
                  [("de9ff51", T("21:51"), "clean", None), ("8fd6b7f", T("22:39"), "clean", None)], lrun, [], [])
    assert tl.approved == tl.selected == T("23:24"), tl.approved            # capped: never ready after its landing
    assert any("never ready" in n for n in tl.notes) and any("before its selection" in n for n in tl.notes)
    # 267: ready 19:10; its thread resolved a conflict, pushed 19:53; landing run 19:53-20:07.
    lrun = Run(2, "c", "pull_request", T("19:53"), T("19:53"), T("20:07"), "success")
    tl = timeline(T("18:49"), T("20:08"), T("19:10"), T("20:07"),
                  [Receipt(T("19:05"), "f00", True), Receipt(T("19:58"), "c", True)], T("19:00"),
                  [("c", T("19:53"), "conflict", None)], lrun, [], [])
    causes = causes_of(tl)
    assert tl.approved == T("19:10") and causes["conflict resolution"] == 43 and causes["refresh run"] == 14, causes
    # K2: the queue waited for main's run from 10:00 to 10:10, by its record; the refresh came at 10:20. With no such
    # wait recorded, the same time is idle, whatever main's run was doing.
    lr = Run(4, "r", "pull_request", T("10:20"), T("10:20"), T("10:30"), "success")
    for waits, main_min, idle in (([(T("10:00"), T("10:10"))], 10, 10), ([], 0, 20)):
        causes = causes_of(timeline(T("09:00"), T("10:31"), T("10:00"), T("10:30"), [], None,
                                    [("r", T("10:20"), "clean", None)], lr, waits, []))
        assert causes.get("waiting for main's run", 0) == main_min and causes["idle before the refresh"] == idle, causes
        assert causes["before readiness"] == 60, causes
    # Two refreshes after selection: waited for main 10:00-10:10, first refresh 10:10 (its run 10:10-10:20), main
    # moved; second refresh 10:40, landing run 10:40-10:50, merged 10:51.
    lr2 = Run(7, "r2", "pull_request", T("10:40"), T("10:40"), T("10:50"), "success")
    causes = causes_of(timeline(T("09:00"), T("10:51"), T("10:00"), T("10:50"), [], None,
                                [("r1", T("10:10"), "clean", (T("10:10"), T("10:20"))), ("r2", T("10:40"), "clean", None)],
                                lr2, [(T("10:00"), T("10:10"))], []))
    assert causes["waiting for main's run"] == 10 and causes["refresh run"] == 20, causes
    assert causes["idle before the refresh"] == 20, causes
    # A hold over the wait for main cuts that wait, not idle time: 0 waiting for main, 20 idle, 10 held.
    lr3 = Run(9, "r", "pull_request", T("10:30"), T("10:30"), T("10:40"), "success")
    causes = causes_of(timeline(T("09:00"), T("10:41"), T("10:00"), T("10:40"), [], None,
                                [("r", T("10:30"), "clean", None)], lr3, [(T("10:10"), T("10:20"))], [(T("10:10"), T("10:20"))]))
    assert "waiting for main's run" not in causes and causes["idle before the refresh"] == 20, causes
    assert causes["held"] == 10, causes
    # I12 L10: 309, ready 09:54, waited for 310 until 10:29; the queue took it then.
    causes = causes_of(timeline(T("08:00"), T("10:41"), T("09:54"), T("10:40"), [], T("10:29"), [], None, [], [],
                                [(T("09:00"), T("10:20"))]))
    assert causes["waiting for a prerequisite"] == 26 and causes["waiting for the front"] == 9, causes
    # Reported alone, or after a landing before the prerequisite's: the wait is the same.
    for prev in (None, T("09:58")):
        causes = causes_of(timeline(T("08:00"), T("10:41"), T("09:54"), T("10:40"), [], prev, [], None, [], [],
                                    [(T("09:00"), T("10:29"))]))
        assert causes["waiting for a prerequisite"] == 35 and "waiting for the front" not in causes, causes
    # A hold inside a wait is counted as held.
    tl = timeline(T("18:49"), T("20:08"), T("19:10"), T("20:07"), [], None, [], None, [], [(T("19:30"), T("19:40"))])
    assert round(sum(s.length for s in tl.stages if s.cause == "held")) == 10
    # I10 K3: the last applicable gate, by name; one that did not apply is no gate.
    assert last_gate(T("10:00"), T("10:41"), T("09:50")) == ("memo comparison", T("10:41"))
    assert last_gate(T("10:00"), None, T("10:05")) == ("review", T("10:05")) and last_gate(None, None, None) is None
    assert passed_at([Check(MEMO_CHECK, None, T("10:00"), "failure")], MEMO_CHECK) is None
    # I11 K2: the burst of 22 December: 299, ready at 04:45, was passed by 296, 298, 300 and 304; a change that wasn't
    # ready yet when the younger one was selected was not overtaken.
    ages = [Age(296, T("04:50"), T("04:54"), T("05:10")), Age(298, T("04:53"), T("05:10"), T("05:33")),
            Age(300, T("05:18"), T("05:33"), T("05:55")), Age(304, T("05:44"), T("05:55"), T("06:10")),
            Age(299, T("04:45"), T("06:10"), T("06:30"))]
    assert overtakes(ages) == {296: [], 298: [], 300: [], 304: [], 299: [296, 298, 300, 304]}
    assert overtakes([Age(1, T("10:05"), T("10:00"), T("10:20")), Age(2, T("10:02"), T("10:20"), T("10:30"))]) == {1: [], 2: []}
    self_test_pairs(T)
    self_test_every(T)
    self_test_work(T)
    print("merge-log: self-test passed (readiness capped, conflict resolution, recorded waits, holds, overtakes, shadow, work)")
    return 0


def self_test_every(T: Callable[[str], datetime]) -> None:
    """I13 Q9: a conflicted and a lone landing are in the table, and the series beside it is unchanged by them."""
    def one(n: int, opened: str, ready: str, merged: str, mended: bool = False) -> Landing:
        return Landing(n, "", T(opened), T(merged), "", T(opened), T(ready), T(ready), None, None, "none", None, None, 0, 0, None, mended=mended)
    every = [one(1, "10:00", "10:20", "10:30"), one(2, "10:00", "10:25", "10:50"), one(3, "09:00", "11:00", "12:00", True)]
    text = "\n".join(every_landing(every, [1, 2]))
    assert "| 3 | 09:00 | 12:00 | 180 | 60 | conflict, alone, not in the series |" in text and "| 1 | 10:00 | 10:30 | 30 | 10 | - |" in text, text
    assert "Every landing (3), from the first readiness to landing: median 25.0 min, longest 60, within 45 minutes 2 of 3" in text, text
    assert "The series (2), from opening to landing: median 40.0 min, longest 50" in text, text


def self_test_work(T: Callable[[str], datetime]) -> None:
    """I23 Y5: the clock's figures come from the run's jobs, the work from the build job's log."""
    def job(n: int, name: str, start: str, end: str, how: str = "success") -> dict[str, Any]:
        a, b = f"2026-12-20T{start}:00Z", f"2026-12-20T{end}:00Z"
        return {"id": n, "name": name, "conclusion": how, "started_at": a, "completed_at": b,
                "steps": [{"name": "Build", "conclusion": how, "started_at": a, "completed_at": b}]}
    log = "2026-12-20T10:09:00.1234567Z ✔ [1/2] Built A (90s)"
    green = job(3, REQUIRED_CHECK, "10:14", "10:15")
    got = build_of("7", T("10:00"), [job(1, BUILD_CHECK, "10:02", "10:10"), green], {1: log}.__getitem__)
    assert (got.verdict_s, got.before_s, got.step_s, got.after_s) == (900, 120, 480, 300) and got.work is not None and got.work.seconds == 90, got
    gone = build_of("7", T("10:00"), [job(1, BUILD_CHECK, "10:02", "10:10"), green], lambda _: "")
    assert gone.work is None and gone.step_s == 480
    docs = build_of("7", T("10:00"), [job(1, BUILD_CHECK, "10:02", "10:02", "skipped"), green], lambda _: log)
    assert docs.work is None and docs.before_s is None and docs.verdict_s == 900


def self_test_pairs(T: Callable[[str], datetime]) -> None:
    """I12 T3 and L8, L9: signed savings, the rates kept apart."""
    # 313, 22 December: the refresh's build ran from 11:10; the early build of the same tree failed at 11:17. It was a loss
    # in both rules: seven minutes for a run that waited, a look-up for one that races.
    red = Pair(313, 312, False, True, T("11:17"), False, 420, 9, 40, T("11:10"), T("11:18"), None)
    assert red.fate == "red" and not red.there and saving(red) == -LOOKUP_MIN and round(saving_if_waited(red), 1) == -7.1
    never = replace(red, early_ended=None)
    assert never.fate == "late" and saving(never) < 0 and round(saving_if_waited(never), 1) == -10.1
    good = replace(red, early_ok=True, early_ended=T("11:08"), end=T("11:22"))
    assert good.there and good.fate == "unused" and saving(good) == 11 == saving_if_waited(good)
    assert saving(replace(good, early_ended=T("11:18"))) == 3 and saving_if_waited(replace(good, early_ended=T("11:18"))) == 3
    late = replace(good, early_ended=T("11:30"))
    assert late.fate == "late" and not late.there and saving(late) < 0 and round(saving_if_waited(late), 1) == -10.1
    assert saving(replace(good, early_ended=T("11:21"), end=T("11:22"))) == -1, "it arrived with the build's end"
    other = replace(good, exact=False)
    assert saving(other) == saving_if_waited(other) == -LOOKUP_MIN
    # A run that two early builds were made for counts once: with the one that its job names, else the newest to be had.
    first, second = replace(good, early_runs=frozenset({5})), replace(good, early_ended=T("11:09"), early_runs=frozenset({6}))
    assert serving([first, second]) == (second, [first]) and serving([first]) == (first, [])
    assert serving([first, late]) == (first, [late]) and serving([red, late]) == (late, [red]) and serving([first, other]) == (first, [other])
    took = early_build.Told("used", early_build.Fetch(run=5, lookup_s=3, fetch_s=20, unpack_s=10, mb=300), 60, 30, 4, 0, 0)
    named = [replace(p, told=took) for p in (first, second)]
    assert serving(named) == (named[0], [named[1]]) and serving(named[::-1]) == (named[0], [named[1]])
    # What the job itself told.
    fetched = early_build.Fetch(run=5, lookup_s=3, fetch_s=20, unpack_s=10, mb=300)
    used = replace(good, told=early_build.Told("used", fetched, 60, 30, 4, 0, 0))   # of 40 modules: ten minutes at its own pace
    pace = replace(good, early_build_s=778, early_compiled=199, told=early_build.Told("used", fetched, 522.4, 1.5, 187, 0, 0))
    assert 0.5 < saving(pace) < 0.6, "323: by its own pace, not by the slower machine's"
    assert used.fate == "used" and saving(used) == (420 - 90) / 60
    dear = replace(used, told=early_build.Told("used", fetched, 400, 60, 4, 0, 0))
    assert saving(dear) < 0, "a store taken just before the build's end is a loss, and shows as one"
    failed = early_build.Told("none", early_build.Fetch(lookup_s=3, wait_s=400, why="it concluded failure"), 480, 0, 9, 0, 1)
    assert replace(red, told=failed).fate == "red" and saving(replace(red, told=failed)) == -3 / 60
    slow = early_build.Told("late", early_build.Fetch(run=5, lookup_s=3), 30, 0, 9, 0, 0)
    assert replace(good, told=slow).fate == "late" and saving(replace(good, told=slow)) == -0.5, "it was being fetched: at most all of it"
    broken = early_build.Told("broken", early_build.Fetch(run=5, lookup_s=3, fetch_s=20, failed=True, why="x"), 300, 0, 9, 0, 0)
    assert replace(good, told=broken).fate == "unused" and saving(replace(good, told=broken)) == -23 / 60
    # I13 Q8: one clock, against the ordinary builds of the same tree that compiled about as much.
    clock = replace(used, told=early_build.Told("used", fetched, 60, 30, 4, 0, 0, 100.0), main_build_s=600, main_compiled=41)
    assert clock.like == [420, 600] and replace(clock, main_compiled=9).like == [420] and replace(clock, exact=False).like == []
    # An early build taken though documents had landed in between (CB3, 24 December) is one that could be used, and was.
    papers = replace(clock, exact=False, told=replace(clock.told, fetch=replace(fetched, why=early_docs.DOCUMENTATION_ONLY))
                     if clock.told is not None else None)
    assert papers.fits and papers.there and papers.fate == "used" and papers.like == clock.like and saving(papers) == saving(clock)
    said = "\n".join(pair_report([papers, other], []))
    assert "| but for documents | used |" in said and "exactly: 0 of 2, and but for documents 1. There when wanted: 1 of 1. Used: 1 of 1." in said, said
    # One build is the measure: of two runs of one commit the newest that succeeded, not their sum, nor one that failed.
    def job(n: int, start: str, end: str, how: str) -> dict[str, Any]:
        return {"id": n, "steps": [{"name": "Set up job", "conclusion": "success", "started_at": None, "completed_at": None},
                                   {"name": "Build", "conclusion": how, "started_at": f"2026-12-22T{start}:00Z", "completed_at": f"2026-12-22T{end}:00Z"}]}
    runs = [job(1, "10:00", "10:09", "success"), job(2, "10:00", "10:07", "success"), job(3, "10:00", "10:20", "failure")]
    assert one_build(runs) == (420.0, 2) and one_build(runs[2:]) is None
    said = "\n".join(pair_report([clock, used], []))
    assert "(1 pairs): from +5.3 to +8.3 min." in said and "| 100 | 420, 600 | +5.5 |" in said, said
    text = "\n".join(pair_report([red, used, other, replace(late, by_hand=True)], [12.0]))
    assert "for 48 runner minutes of early builds, 12 of them for no run" in text and "for 7 runner" in "".join(pair_report([], [7.0]))
    assert "Predicted exactly: 3 of 4, and but for documents 0. There when wanted: 1 of 3. Used: 1 of 3." in text and "1 so far, no red and no late and no unused one;" in text, text
    assert "(by hand)" in text and "| -0.1 (r) |" in text and "| +5.5 |" in text, text


def parse_pair(s: str) -> tuple[str, int, int | None]:
    m = re.fullmatch(r"([0-9a-f]{40}):(\d+)(?::(\d+))?", s)
    if m is None:
        raise argparse.ArgumentTypeError(f"bad pair {s!r}: COMMIT:RUN or COMMIT:RUN:ATTEMPT")
    return m.group(1), int(m.group(2)), int(m.group(3)) if m.group(3) else None


def parse_hold(s: str) -> tuple[int, datetime, datetime]:
    try:
        pr, rest = s.split(":", 1)
        a, b = rest[:20], rest[21:]
        return int(pr), need(ts(a), "hold start"), need(ts(b), "hold end")
    except (ValueError, IndexError, RuntimeError) as e:
        raise argparse.ArgumentTypeError(f"bad hold {s!r}: {e}") from e


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--hold", action="append", default=[], type=parse_hold)
    ap.add_argument("--pair", action="append", default=[], type=parse_pair, metavar="COMMIT:RUN[:ATTEMPT]")
    ap.add_argument("prs", nargs="+", type=int)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    holds: dict[int, list[tuple[datetime, datetime]]] = {}
    for pr, a, b in args.hold:
        holds.setdefault(pr, []).append((a, b))
    landed = [gh_json(f"repos/{args.repo}/pulls/{n}")["merged_at"] or "9" for n in args.prs]
    if landed != sorted(landed):
        order = " ".join(str(n) for _, n in sorted(zip(landed, args.prs)))
        print(f"merge-log: the pull requests are not in landing order; that is: {order}", file=sys.stderr)
        return 2
    ls: list[Landing] = []
    prev: datetime | None = None
    for n in args.prs:
        x = landing(args.repo, n, prev, holds.get(n, []))
        assert x.selected >= x.approved, n
        assert all(s.end >= s.start for s in x.stages), n
        # K2: a time at the front can't exceed approval to landing.
        assert minutes(x.merged - x.selected) <= x.approval_to_landing + 1e-6, n
        ls.append(x)
        prev = x.merged
    print(report(ls))
    print("\n".join(early_builds(args.repo, ls, args.pair)))
    print("\n".join(work_report(args.repo, ls)))
    known = {x.number: x for x in ls}
    ends = [str(gh_json(f"repos/{args.repo}/pulls/{n}")["merge_commit_sha"]) for n in (args.prs[0], args.prs[-1])]
    numbers = landed_between(*ends)
    assert set(args.prs) <= set(numbers), "a landing that `main` doesn't show"
    print("\n".join(every_landing([known.get(n) or landing(args.repo, n, None, holds.get(n, [])) for n in numbers], args.prs)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
