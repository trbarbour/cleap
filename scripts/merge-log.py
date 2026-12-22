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
the longest wait, the overtakes, and the shadow runs against the refreshes they predicted (I11 K7).

Usage:
    scripts/merge-log.py [--repo OWNER/NAME] [--hold PR:START:END ...] PR [PR ...]
    scripts/merge-log.py --self-test

The pull requests are given in landing order. Times are UTC. A hold (Tim's) is given as
`PR:YYYY-MM-DDTHH:MM:SSZ:YYYY-MM-DDTHH:MM:SSZ` and its overlap with any wait is counted as "held".
Needs `gh` with read access, run inside a clone of the repository (it fetches `refs/pull/N/head` to
classify each refresh with `git merge-tree`). Prints Markdown on stdout. Exit 2 on bad arguments.
"""
from __future__ import annotations

import argparse
import json
import statistics
import re
import subprocess
import sys
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from typing import Any, Final

import integration_record as record   # the events that integrate.py wrote, and the rule of readiness (I11 K1)
from integration_record import Receipt
from integrate import (MEMO_CHECK, REQUIRED_CHECK, REVIEW_KEPT, codex_receipts, frozen_and_after, in_this_repository,
                       load_record, memo_paths, memo_touched, merge_kind, readiness)   # one reader of each

CAUSES: Final = (
    "before readiness",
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

    @property
    def approval_to_landing(self) -> float:
        return minutes(self.merged - self.approved)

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
             main_waits: list[tuple[datetime, datetime]], holds: list[tuple[datetime, datetime]]) -> Timeline:
    """The pure part: approval, selection, the refresh, and each wait's cause, from what the API and the record gave.
    `ready`: K1's readiness (None: never, before the merge). `done_head`: when every check on the landing head had
    completed green (None: never). `main_waits`: when the queue waited for `main`'s run, by its record (K2). `refreshes`: each merge of main as (sha, pushed, kind, the start and end of
    its pull request run), in push order."""
    notes: list[str] = []
    if ready is None:
        notes.append("never ready before its merge by K1's rule; readiness taken as the merge")
    approved = merged if ready is None else min(ready, merged)
    selected = max(approved, prev_landing) if prev_landing is not None else approved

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
                        Stage("waiting for the front", approved, selected)]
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
                  lrun, waits, holds)
    minutes_on = {sha: sum(runner_minutes_of(repo, r.run_id) for r in rs) for sha, rs in runs_by_sha.items()}
    runner = minutes_on.get(head, 0.0)
    unused = sum(m for sha, m in minutes_on.items() if sha != head and not record.head_was_used(sha, segment, receipts, events))
    return Landing(number, pr["title"], opened, merged, frozen, frozen_pushed, tl.approved, tl.selected,
                   tl.refresh, tl.refresh_pushed, tl.refresh_kind, lrun, last_check, runner,
                   sum(minutes_on.values()) - runner, gate, tl.stages, tl.notes, written is not None, unused, events)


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
    head = ["PR", "opened", "ready", "selected", "refresh", "landed", "ready to landing", "overtaken by",
            "last gate", "last gate to landing", *CAUSES, "runner min", "superseded runs min", "of them unused", "landing run"]
    lines = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for x in ls:
        per = {c: sum(s.length for s in x.stages if s.cause == c) for c in CAUSES}
        lr = "-" if x.landing_run is None else f"{x.landing_run.run_id} ({x.landing_run.wall:.0f} min)"
        lines.append(f"| {x.number} | {hm(x.opened)} | {hm(x.approved)}{'' if x.recorded else ' (r)'} | {hm(x.selected)} | "
                     f"{hm(x.refresh_pushed)} ({x.refresh_kind}) | {hm(x.merged)} | {x.approval_to_landing:.0f} | {' '.join(map(str, over[x.number])) or '-'} | "
                     + ("- | - | " if x.last_gate is None else f"{x.last_gate[0]} | {x.gate_to_landing:.1f} | ")
                     + " | ".join(f"{per[c]:.0f}" for c in CAUSES) + f" | {x.runner_minutes:.0f} | {x.superseded_minutes:.0f} | {x.unused_minutes:.0f} | {lr} |")
    a2l = [x.approval_to_landing for x in ls]
    g2l = [x.gate_to_landing for x in ls if x.last_gate is not None]
    lines.append("")
    lines.append(f"Landings: {len(ls)}. Ready to landing: median {median(a2l):.1f} min, slowest "
                 f"{max(a2l, default=0):.0f}; within 45 minutes: {sum(1 for v in a2l if v <= 45)} of {len(a2l)} "
                 "(targets N3: median 15, nine in ten within 45). "
                 f"Overtakes: {sum(map(len, over.values()))}, most of one change {max(map(len, over.values()), default=0)}.")
    guessed = [str(x.number) for x in ls if not x.recorded]
    if guessed:
        lines.append(f"- (r): readiness reconstructed from GitHub, with no recorded event: {', '.join(guessed)}; for these "
                     "a wait for main's run is not known and counts as idle")
    for x in ls:
        lines.extend(f"- PR {x.number}: overtaken by {e.by}: {e.reason or 'no reason given'}"
                     for e in record.overtakes_of(x.events))
        lines.extend(f"- PR {x.number}: blocked {hm(e.at)} by {e.by}" for e in x.events if isinstance(e, record.Blocked))
        lines.extend(f"- PR {x.number}: unblocked {hm(e.at)}" for e in x.events if isinstance(e, record.Unblocked))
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


def shadow_saving(build_start: datetime, build_end: datetime, shadow_end: datetime | None, exact: bool) -> float:
    """K7: the minutes that the landing would have been earlier, had its refresh restored the shadow's store: from when
    the build job runs and the store is there and fetched (a minute, as in the brief's replay) to when that job ended.
    The queue for a runner before it isn't saved. 0 when the tree differs or the store came too late."""
    if not exact or shadow_end is None:
        return 0.0
    return max(0.0, minutes(build_end - max(build_start, shadow_end)) - 1.0)


def early_build_used(build_log: str) -> bool:
    """Did this build job restore an early build? Its own printed line says so (ci.yml, CB3), not the echo of its script."""
    return re.search(r"^\S+Z early-build: used run \d+\s*$", build_log, re.M) is not None


def shadow_rows(repo: str, ls: list[Landing]) -> list[str]:
    """K7's table: each change that a shadow run was started for, against the refresh it was meant to predict."""
    rows: list[str] = []
    total = 0.0
    hits = uses = 0
    for x in ls:
        for e in x.events:
            if not isinstance(e, record.Shadow):
                continue
            runs = gh_json(f"repos/{repo}/actions/runs?head_sha={e.commit}&per_page=20")["workflow_runs"]
            done = [r for r in runs if r["status"] == "completed"]
            ended = max((need(ts(r["updated_at"]), "shadow run") for r in done if r["conclusion"] == "success"), default=None)
            cost = sum(runner_minutes_of(repo, r["id"]) for r in runs)
            # Later merges of `main` can only follow a refresh: the shadow predicts the first one after it.
            after = [r for r in x.events if isinstance(r, record.Refreshed) and r.at >= e.at]
            if not after:
                rows.append(f"| {x.number} | {e.front} | - | {hm(ended)} | no refresh | - | - | {cost:.0f} | - |")
                continue
            tree = subprocess.run(["git", "rev-parse", f"{after[0].head}^{{tree}}"], capture_output=True, text=True,
                                  check=True).stdout.strip()
            exact = tree == e.tree
            hits += exact
            built, wall, saving, used = "-", 0.0, 0.0, False
            for r in ci_runs(repo, after[0].head)[-1:]:
                for j in gh_pages(f"repos/{repo}/actions/runs/{r.run_id}/jobs", "jobs"):
                    if j["name"] == BUILD_CHECK and j["completed_at"]:
                        a, b = need(ts(j["started_at"]), "build"), need(ts(j["completed_at"]), "build")
                        wall, saving = minutes(b - a), shadow_saving(a, b, ended, exact)
                        out = subprocess.run(["gh", "api", f"repos/{repo}/actions/jobs/{j['id']}/logs"],
                                             capture_output=True, text=True, check=False)
                        built = str(out.stdout.count("] Built ")) if out.returncode == 0 else "?"
                        used = early_build_used(out.stdout)
            uses += used
            total += 0.0 if used else saving
            rows.append(f"| {x.number} | {e.front} | {'yes' if exact else 'no'} | {hm(ended)} | {hm(after[0].at)} | {built} | "
                        f"{wall:.1f} | {cost:.0f} | {'used' if used else f'{saving:.1f}'} |")
    if not rows:
        return []
    return ["", "| change | front | tree as predicted | shadow ended | refresh | jobs the refresh built | its build, min | "
            "shadow runner min | would have saved, min |", "|" + "---|" * 9, *rows, "",
            f"Shadow runs: {len(rows)}; the tree was as predicted {hits} times; {uses} were used by the refresh; "
            f"{total:.1f} minutes in all would have been saved on the others."]


def self_test() -> int:
    """K2's rules on recorded data: PR 271 (merged before its memo check completed) and PR 267 (a conflicted
    refresh after selection), with times from the API as of 21 December. Readiness itself is tested in
    scripts/integration_record.py."""
    def T(hm_: str, day: int = 20) -> datetime:
        return datetime(2026, 12, day, int(hm_[:2]), int(hm_[3:5]), tzinfo=timezone.utc)

    def causes_of(tl: Timeline) -> dict[str, int]:
        return {c: round(sum(x.length for x in tl.stages if x.cause == c)) for c in {x.cause for x in tl.stages}}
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
    # I11 K7: the saving is what is left of the build after the store is there and fetched; none for another tree.
    assert shadow_saving(T("10:00"), T("10:12"), T("09:58"), True) == 11 and shadow_saving(T("10:00"), T("10:12"), T("10:08"), True) == 3
    assert shadow_saving(T("10:00"), T("10:12"), T("10:20"), True) == 0 and shadow_saving(T("10:00"), T("10:12"), T("09:58"), False) == 0
    t = "2026-12-22T11:00:00.1234567Z "
    assert early_build_used(f"{t}x\n{t}early-build: used run 51\n{t}y")
    assert not early_build_used(f'{t}\x1b[36;1m  echo "early-build: used run 51"\x1b[0m\n')
    print("merge-log: self-test passed (readiness capped, conflict resolution, recorded waits, holds, overtakes, shadow)")
    return 0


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
    print("\n".join(shadow_rows(args.repo, ls)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
