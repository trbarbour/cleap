#!/usr/bin/env python3
"""Stage timing of landed pull requests, from GitHub's API (step I7.1, doc/TASK-I7.md K1, K2).

For each landed pull request it computes: opened; the frozen head (the last commit that is not a
merge of `main`) and when it was pushed; each CI run (queue, runner start, end, verdict); Codex's
last receipt; approval (the first moment the frozen head had every check complete and a Codex receipt
with no finding open); selection (the later of approval and the previous landing); the refresh (the
first merge of `main` pushed after selection) and its run; merge. Each wait gets one cause from a
fixed list (K1). Per round it prints the medians and slowest stages, the ready queue's length,
landings per busy hour, runner minutes per landing (a superseded head's runs apart), the last gate that applied
(`all green`, the memo comparison, the review) and the time from it to the merge (I10 K3), and the two figures of N3
(doc/integration/PLAN.md): the median from approval to landing and the share within 45 minutes.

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
import subprocess
import sys
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from typing import Any, Final

from integrate import (MEMO_CHECK, REQUIRED_CHECK, REVIEW_KEPT, codex_summary, in_this_repository, memo_paths,
                       memo_touched, merge_kind)   # one classifier of a refresh, one parser of Codex's state

CAUSES: Final = (
    "own CI and review",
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

CODEX_LOGINS: Final = ("chatgpt-codex-connector[bot]",)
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


@dataclass(frozen=True)
class CodexReceipt:
    at: datetime
    sha: str
    clean: bool


def codex_receipts(repo: str, number: int) -> list[CodexReceipt]:
    """Codex's receipts: "Reviewed commit: `sha`", clean ("Didn't find any major issues") or not."""
    out: list[CodexReceipt] = []
    for c in gh_pages(f"repos/{repo}/issues/{number}/comments"):
        if c["user"]["login"] not in CODEX_LOGINS:
            continue
        body: str = c["body"]
        summary = codex_summary(body)
        if summary is not None:
            # The newer form (scripts/integrate.py, codex_summary): its time is when it was last edited.
            out.append(CodexReceipt(need(ts(c["updated_at"]), "comment"), summary[0], summary[1]))
            continue
        if "codex-review-receipt" not in body or "Reviewed commit:" not in body:
            continue
        sha = body.split("Reviewed commit:", 1)[1].split("`")[1]
        out.append(CodexReceipt(need(ts(c["created_at"]), "comment"), sha, "Didn't find any major issues" in body))
    for r in gh_pages(f"repos/{repo}/pulls/{number}/reviews"):
        if r["user"]["login"] not in CODEX_LOGINS or not r.get("commit_id"):
            continue
        out.append(CodexReceipt(need(ts(r["submitted_at"]), "review"), r["commit_id"], False))
    return sorted(out, key=lambda x: x.at)


def last_gate(all_green: datetime | None, memo: datetime | None, review: datetime | None) -> tuple[str, datetime] | None:
    """I10 K3: the gate that passed last among those that applied (None: it did not apply, or never passed)."""
    gates = [(n, t) for n, t in (("all green", all_green), ("memo comparison", memo), ("review", review)) if t is not None]
    return max(gates, key=lambda g: g[1]) if gates else None


def passed_at(cs: list[Check], name: str) -> datetime | None:
    """When the check `name` last passed on a head; None when it did not run there or did not pass."""
    return max((c.completed for c in cs if c.name == name and c.conclusion == "success" and c.completed is not None),
               default=None)


def review_gate(receipts: list[CodexReceipt], eligible: list[str], merged: datetime) -> datetime | None:
    """When the review state that the landing used became clean: the first clean receipt, on a commit whose review
    counts for the landing head, after the last finding before the merge."""
    seen = [r for r in receipts if r.at <= merged and any(e.startswith(r.sha) or r.sha.startswith(e) for e in eligible)]
    since: datetime | None = None
    for r in sorted(seen, key=lambda r: r.at):
        since = (since if since is not None else r.at) if r.clean else None
    return since


def overlap(a0: datetime, a1: datetime, b0: datetime, b1: datetime) -> timedelta:
    lo, hi = max(a0, b0), min(a1, b1)
    return hi - lo if hi > lo else timedelta(0)


def union_length(spans: list[tuple[datetime, datetime]]) -> timedelta:
    """The length of the union of intervals (overlapping runs of main counted once)."""
    total, end = timedelta(0), None
    for a, b in sorted(x for x in spans if x[1] > x[0]):
        if end is None or a > end:
            total += b - a
            end = b
        elif b > end:
            total += b - end
            end = b
    return total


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


def main_runs(repo: str, since: datetime, until: datetime) -> list[Run]:
    """`main`'s push runs that overlap the window."""
    out: list[Run] = []
    for r in gh_pages(f"repos/{repo}/actions/runs?branch=main&event=push", key="workflow_runs"):
        if r["name"] != CI_WORKFLOW:
            continue
        q, s, e = ts(r["created_at"]), ts(r["run_started_at"]), ts(r["updated_at"])
        if q is None or s is None or e is None:
            continue
        if e < since:
            break
        if q <= until:
            out.append(Run(r["id"], r["head_sha"], "push", q, s, e, r["conclusion"]))
    return out


@dataclass(frozen=True)
class Timeline:
    approved: datetime
    selected: datetime
    refresh: str | None
    refresh_pushed: datetime | None
    refresh_kind: str
    stages: list[Stage]
    notes: list[str]


def review_clean_from(receipts: list[CodexReceipt], eligible: list[str], start: datetime) -> datetime | None:
    """The first moment at or after `start` when Codex's review state on the frozen head is clean: replaying
    its events on the eligible commits (the frozen head and the merges of main after it), a clean receipt makes
    the state clean and a finding makes it unclean; events on older heads are ignored, whenever they arrive.
    None if it is never clean from `start` on."""
    def ok(sha: str) -> bool:
        return any(e.startswith(sha) or sha.startswith(e[:10]) for e in eligible)
    relevant = [r for r in sorted(receipts, key=lambda r: r.at) if ok(r.sha)]
    state_clean, since = False, None
    for r in relevant:
        if r.at > start and state_clean:
            return max(start, since) if since is not None else start
        if r.clean and not state_clean:
            state_clean, since = True, r.at
        elif not r.clean:
            state_clean, since = False, None
    return max(start, since) if state_clean and since is not None else None


def timeline(opened: datetime, merged: datetime, frozen: str, eligible: list[str], frozen_pushed: datetime,
             done_frozen: datetime | None, done_head: datetime | None, receipts: list[CodexReceipt],
             prev_landing: datetime | None,
             refreshes: list[tuple[str, datetime, str, tuple[datetime, datetime] | None]], lrun: Run | None,
             mains: list[Run], holds: list[tuple[datetime, datetime]]) -> Timeline:
    """The pure part: approval, selection, the refresh, and each wait's cause, from what the API gave.
    `done_frozen`/`done_head`: when every check on the frozen head / the landing head had completed green
    (None: never). `refreshes`: each merge of main as (sha, pushed, kind, the start and end of
    its pull request run), in push order."""
    notes: list[str] = []
    # Approval: every check on the frozen head complete, and a clean receipt for it (or, when the
    # frozen head's own review had a finding, the first clean receipt after it).
    done = done_frozen
    if done is None:
        notes.append("the frozen head's checks did not all complete green; approval taken at the landing head")
        done = done_head
    start = max(t for t in (done, frozen_pushed) if t is not None)
    codex_at = review_clean_from(receipts, eligible, start)
    if codex_at is None:
        notes.append("no clean Codex review state found; approval from checks alone")
    approved = max(t for t in (start, codex_at) if t is not None)
    if approved > merged:
        notes.append("approval computed after the merge (merged before every check completed); capped")
        approved = merged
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

    raw: list[Stage] = [Stage("own CI and review", opened, approved),
                        Stage("waiting for the front", approved, selected)]
    t = selected
    after = [r for r in refreshes if r[1] > t]
    if after and lrun is not None and lrun.head == after[-1][0]:
        if len(after) > 1:
            notes.append(f"{len(after)} refreshes after selection (main moved during integration)")
        prev_run: tuple[datetime, datetime] | None = None
        for sha, pushed, k, run in after:
            if k in REVIEW_KEPT:
                # On the actual intervals of [t, pushed]: a push run of main going, else the superseded
                # refresh's own run, else idle (so holds, applied later, cut the right cause).
                raw.extend(paint(t, pushed, [("waiting for main's run", [(m.queued, m.ended) for m in mains]),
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


def landing(repo: str, number: int, prev_landing: datetime | None, mains: list[Run],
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
    at = [c["sha"] for c in commits].index(frozen)
    eligible = [c["sha"] for c in commits[at:]]   # the frozen head and the merges of main after it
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
    gate = last_gate(passed_at(head_checks, REQUIRED_CHECK) or passed_at(head_checks, BUILD_CHECK), memo,
                     review_gate(receipts, counts, merged))
    tl = timeline(opened, merged, frozen, eligible, frozen_pushed, all_checks_done(checks(repo, frozen)), last_check,
                  receipts, prev_landing, refreshes, lrun, mains, holds)
    minutes_on = {sha: sum(runner_minutes_of(repo, r.run_id) for r in rs) for sha, rs in runs_by_sha.items()}
    runner = minutes_on.get(head, 0.0)
    return Landing(number, pr["title"], opened, merged, frozen, frozen_pushed, tl.approved, tl.selected,
                   tl.refresh, tl.refresh_pushed, tl.refresh_kind, lrun, last_check, runner,
                   sum(minutes_on.values()) - runner, gate, tl.stages, tl.notes)


def median(xs: list[float]) -> float:
    return statistics.median(xs) if xs else 0.0


def report(ls: list[Landing]) -> str:
    head = ["PR", "opened", "approved", "selected", "refresh", "landed", "approval to landing",
            "last gate", "last gate to landing", *CAUSES, "runner min", "superseded runs min", "landing run"]
    lines = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for x in ls:
        per = {c: sum(s.length for s in x.stages if s.cause == c) for c in CAUSES}
        lr = "-" if x.landing_run is None else f"{x.landing_run.run_id} ({x.landing_run.wall:.0f} min)"
        lines.append(f"| {x.number} | {hm(x.opened)} | {hm(x.approved)} | {hm(x.selected)} | "
                     f"{hm(x.refresh_pushed)} ({x.refresh_kind}) | {hm(x.merged)} | {x.approval_to_landing:.0f} | "
                     + ("- | - | " if x.last_gate is None else f"{x.last_gate[0]} | {x.gate_to_landing:.1f} | ")
                     + " | ".join(f"{per[c]:.0f}" for c in CAUSES) + f" | {x.runner_minutes:.0f} | {x.superseded_minutes:.0f} | {lr} |")
    a2l = [x.approval_to_landing for x in ls]
    g2l = [x.gate_to_landing for x in ls if x.last_gate is not None]
    lines.append("")
    lines.append(f"Landings: {len(ls)}. Approval to landing: median {median(a2l):.1f} min, slowest "
                 f"{max(a2l, default=0):.0f}; within 45 minutes: {sum(1 for v in a2l if v <= 45)} of {len(a2l)} "
                 "(targets N3: median 15, nine in ten within 45).")
    names = [x.last_gate[0] for x in ls if x.last_gate is not None]
    lines.append(f"- last gate to landing: median {median(g2l):.1f} min, slowest {max(g2l, default=0):.1f}; the last gate was "
                 + ", ".join(f"{n} {names.count(n)} times" for n in sorted(set(names))))
    for c in CAUSES:
        vs = [sum(s.length for s in x.stages if s.cause == c) for x in ls]
        if any(vs):
            lines.append(f"- {c}: median {median(vs):.1f} min, slowest {max(vs):.0f}")
    # The ready queue: changes approved and not landed, sampled at each approval and landing.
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
                 f"{median([x.superseded_minutes for x in ls]):.0f}, slowest {max((x.superseded_minutes for x in ls), default=0):.0f}")
    for x in ls:
        for n in x.notes:
            lines.append(f"- PR {x.number}: {n}")
    return "\n".join(lines)


def self_test() -> int:
    """K2's rules on recorded data: PR 271 (merged before its memo check completed) and PR 267 (a conflicted
    refresh after selection), with times from the API as of 21 December."""
    def T(hm_: str, day: int = 20) -> datetime:
        return datetime(2026, 12, day, int(hm_[:2]), int(hm_[3:5]), tzinfo=timezone.utc)
    # 271: frozen head 68b0a41 (21:51) had no run; the landing head's checks completed 00:32 (21st), after
    # the merge at 23:24; refreshed cleanly at 22:39, landing run 22:39-22:49; previous landing 22:25.
    lrun = Run(1, "8fd6b7f", "pull_request", T("22:39"), T("22:39"), T("22:49"), "success")
    tl = timeline(T("21:02"), T("23:24"), "68b0a41", ["68b0a41", "8fd6b7f"], T("21:51"), None, T("00:32", 21),
                  [CodexReceipt(T("21:04"), "34fff09768", True)], T("22:25"),
                  [("de9ff51", T("21:51"), "clean", None), ("8fd6b7f", T("22:39"), "clean", None)], lrun, [], [])
    assert tl.approved == T("23:24"), tl.approved            # capped: never approved before landing
    assert any("capped" in n for n in tl.notes) and any("before its selection" in n for n in tl.notes)
    assert tl.selected == tl.approved
    # 267: approved 19:10 on the frozen head; its thread resolved a conflict, pushed 19:53; landing run 19:53-20:07.
    lrun = Run(2, "c", "pull_request", T("19:53"), T("19:53"), T("20:07"), "success")
    tl = timeline(T("18:49"), T("20:08"), "f00", ["f00", "c"], T("19:00"), T("19:10"), T("20:07"),
                  [CodexReceipt(T("19:05"), "f00", True), CodexReceipt(T("19:58"), "c", True)], T("19:00"),
                  [("c", T("19:53"), "conflict", None)], lrun, [Run(3, "m", "push", T("19:32"), T("19:32"), T("19:46"), "success")], [])
    causes = {s.cause: round(s.length) for s in tl.stages}
    assert tl.approved == T("19:10") and causes["conflict resolution"] == 43 and "waiting for main's run" not in causes, causes
    assert causes["refresh run"] == 14, causes
    # Review events replayed: clean 10:05, findings 10:10, checks green 10:20, clean 10:40: approved 10:40.
    rs = [CodexReceipt(T("10:05"), "f00", True), CodexReceipt(T("10:10"), "f00", False),
          CodexReceipt(T("10:40"), "f00", True)]
    assert review_clean_from(rs, ["f00"], T("10:20")) == T("10:40")
    assert review_clean_from(rs[:1], ["f00"], T("10:20")) == T("10:20")
    assert review_clean_from(rs[:2], ["f00"], T("10:20")) is None
    # A late clean receipt for an older head counts for nothing: frozen f00 pushed 10:00, old head's clean
    # receipt 10:05, checks 10:10, f00's clean receipt 10:40: approved 10:40.
    late = [CodexReceipt(T("10:05"), "e00", True), CodexReceipt(T("10:40"), "f00", True)]
    assert review_clean_from(late, ["f00"], T("10:10")) == T("10:40")
    # Two overlapping runs of main count once (selection 10:00, runs 10:00-10:10 twice, refresh 10:20).
    lr = Run(4, "r", "pull_request", T("10:20"), T("10:20"), T("10:30"), "success")
    two = [Run(5, "m", "push", T("10:00"), T("10:00"), T("10:10"), "success"),
           Run(6, "n", "push", T("10:00"), T("10:00"), T("10:10"), "success")]
    tl = timeline(T("09:00"), T("10:31"), "f00", ["f00", "r"], T("09:30"), T("10:00"), T("10:30"),
                  [CodexReceipt(T("09:40"), "f00", True)], None, [("r", T("10:20"), "clean", None)], lr, two, [])
    causes = {s.cause: round(s.length) for s in tl.stages}
    assert causes["waiting for main's run"] == 10 and causes["idle before the refresh"] == 10, causes
    assert union_length([(T("10:00"), T("10:10")), (T("10:05"), T("10:20")), (T("10:30"), T("10:40"))]) == timedelta(minutes=30)
    # Two refreshes after selection: main runs 10:00-10:10, first refresh 10:10 (its run 10:10-10:20), main
    # moved; second refresh 10:40, landing run 10:40-10:50, merged 10:51.
    lr2 = Run(7, "r2", "pull_request", T("10:40"), T("10:40"), T("10:50"), "success")
    tl = timeline(T("09:00"), T("10:51"), "f00", ["f00", "r1", "r2"], T("09:30"), T("10:00"), T("10:50"),
                  [CodexReceipt(T("09:40"), "f00", True)], None,
                  [("r1", T("10:10"), "clean", (T("10:10"), T("10:20"))), ("r2", T("10:40"), "clean", None)], lr2,
                  [Run(8, "m", "push", T("10:00"), T("10:00"), T("10:10"), "success")], [])
    causes = {c: round(sum(x.length for x in tl.stages if x.cause == c)) for c in {x.cause for x in tl.stages}}
    assert causes["waiting for main's run"] == 10 and causes["refresh run"] == 20, causes
    assert causes["idle before the refresh"] == 20, causes
    # A hold over main's run cuts main's run, not idle: selection 10:00, main 10:10-10:20, refresh 10:30,
    # hold 10:10-10:20: 0 waiting for main, 20 idle, 10 held.
    lr3 = Run(9, "r", "pull_request", T("10:30"), T("10:30"), T("10:40"), "success")
    tl = timeline(T("09:00"), T("10:41"), "f00", ["f00", "r"], T("09:30"), T("10:00"), T("10:40"),
                  [CodexReceipt(T("09:40"), "f00", True)], None, [("r", T("10:30"), "clean", None)], lr3,
                  [Run(10, "m", "push", T("10:10"), T("10:10"), T("10:20"), "success")], [(T("10:10"), T("10:20"))])
    causes = {c: round(sum(x.length for x in tl.stages if x.cause == c)) for c in {x.cause for x in tl.stages}}
    assert "waiting for main's run" not in causes and causes["idle before the refresh"] == 20, causes
    assert causes["held"] == 10, causes
    # A hold inside a wait is counted as held.
    tl = timeline(T("18:49"), T("20:08"), "f00", ["f00", "c"], T("19:00"), T("19:10"), T("20:07"),
                  [CodexReceipt(T("19:05"), "f00", True)], None, [], None, [], [(T("19:30"), T("19:40"))])
    assert round(sum(s.length for s in tl.stages if s.cause == "held")) == 10
    # I10 K3: the last applicable gate, by name; one that did not apply is no gate. The review gate is when the state
    # used became clean: a receipt on a commit that doesn't count, and one before a finding, are not it.
    assert last_gate(T("10:00"), T("10:41"), T("09:50")) == ("memo comparison", T("10:41"))
    assert last_gate(T("10:00"), None, T("10:05")) == ("review", T("10:05")) and last_gate(None, None, None) is None
    assert review_gate(rs, ["f00"], T("11:00")) == T("10:40") and review_gate(rs[:2], ["f00"], T("11:00")) is None
    assert review_gate(late, ["f00"], T("11:00")) == T("10:40") and review_gate(late, ["f00"], T("10:20")) is None
    assert passed_at([Check(MEMO_CHECK, None, T("10:00"), "failure")], MEMO_CHECK) is None
    print("merge-log: self-test passed (capped approval, refresh before selection, conflict resolution, holds)")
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
    first = gh_json(f"repos/{args.repo}/pulls/{args.prs[0]}")
    last = gh_json(f"repos/{args.repo}/pulls/{args.prs[-1]}")
    mains = main_runs(args.repo, need(ts(first["created_at"]), "first opened"),
                      need(ts(last["merged_at"]), "last merged") + timedelta(hours=1))
    ls: list[Landing] = []
    prev: datetime | None = None
    for n in args.prs:
        x = landing(args.repo, n, prev, mains, holds.get(n, []))
        assert x.selected >= x.approved, n
        assert all(s.end >= s.start for s in x.stages), n
        # K2: a time at the front can't exceed approval to landing.
        assert minutes(x.merged - x.selected) <= x.approval_to_landing + 1e-6, n
        ls.append(x)
        prev = x.merged
    print(report(ls))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
