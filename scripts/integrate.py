#!/usr/bin/env python3
"""Move the integration queue (step I7.4, doc/TASK-I7.md K10 to K12; doc/CHECKS.md rule 5; CLAUDE.md
"Pull request integration").

The integrator runs it with an ordered list of ready pull requests. For each in turn it:
  1. records `main`;
  2. if the change is behind `main`, waits until the store published for `main`'s tree exists (K7) or, failing
     that, until `main`'s push run for that commit has finished (the old rule), then merges `main` into the
     branch through GitHub's update-branch (the integrator's credentials, K12: a push made with a workflow's
     token would start no run);
  3. waits for every check on the head of the recorded pair to complete;
  4. rechecks both commits (`main` unchanged, head unchanged), every check green, Codex's last receipt on the
     change clean (K11: a conflict-free update of the branch keeps the earlier review);
  5. merges with the head pinned, and logs; then the next.
It stops and reports, exit 1, on: a conflict with `main`, a red check, an unresolved Codex finding, a head that
changed while it worked, or a change that is not open. It never merges two changes at once and never edits a
branch beyond merging `main` into it.

The decision at each step is the pure function `decide` over what was observed (`Obs`), so the rules are tested
without GitHub: `--self-test` runs T6 (a change behind `main` lands; a conflict, a head that moves, a red run
each stop with a reason) and the waits.

Usage:
    scripts/integrate.py [--repo OWNER/NAME] [--dry-run] [--log FILE] [--poll SECONDS] PR [PR ...]
    scripts/integrate.py --self-test

`--dry-run` observes and prints each decision but neither updates a branch nor merges (I8's dry run).
Needs `gh` with write access (the integrator's). Exit 0 when every listed change landed, 1 on a stop, 2 on bad
arguments.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from dataclasses import dataclass, replace
from datetime import datetime, timezone
from typing import Any, Final, Literal

CODEX_LOGIN: Final = "chatgpt-codex-connector[bot]"
REQUIRED_CHECK: Final = "all green"


# ---------------------------------------------------------------------------------------------------------------
# What is observed, and the decision (pure).

@dataclass(frozen=True)
class Check:
    name: str
    completed: bool
    conclusion: str | None


@dataclass(frozen=True)
class Obs:
    """One observation of a change and `main`."""
    pr_open: bool
    main_sha: str
    recorded_main: str          # `main` when this change was taken from the list
    head_sha: str
    recorded_head: str          # the head when the change was taken (moved by our own refresh only)
    behind: bool                # `main` is not an ancestor of the head
    conflict: bool              # GitHub reports the branch cannot merge `main` cleanly
    store_published: bool       # an admissible store exists for `main`'s tree (K7)
    main_run_done: bool         # `main`'s push run for `main_sha` has finished
    checks: tuple[Check, ...]   # every check run on the head
    codex_clean: bool | None    # Codex's last receipt on the change: clean, a finding, or none yet


@dataclass(frozen=True)
class Refresh:
    kind: Literal["refresh"] = "refresh"


@dataclass(frozen=True)
class Wait:
    why: str
    kind: Literal["wait"] = "wait"


@dataclass(frozen=True)
class Merge:
    head: str
    kind: Literal["merge"] = "merge"


@dataclass(frozen=True)
class Stop:
    why: str
    kind: Literal["stop"] = "stop"


Action = Refresh | Wait | Merge | Stop


def decide(o: Obs) -> Action:
    """The next step for one change. Ordered so that a stop is never hidden behind a wait."""
    if not o.pr_open:
        return Stop("the change is not open")
    if o.head_sha != o.recorded_head:
        return Stop(f"the head moved from {o.recorded_head[:10]} to {o.head_sha[:10]} while it was integrated")
    if o.main_sha != o.recorded_main:
        # Another landing happened (not by this loop, which lands one at a time): start this change again.
        return Stop(f"main moved from {o.recorded_main[:10]} to {o.main_sha[:10]}; take the change again")
    if o.behind:
        if o.conflict:
            return Stop("conflict with main: its own thread resolves it (a resolved conflict needs a new review)")
        if o.store_published or o.main_run_done:
            return Refresh()
        return Wait("no store published for main's tree yet, and main's push run is still going (K7 fallback)")
    red = [c.name for c in o.checks if c.completed and c.conclusion not in ("success", "skipped", "neutral")]
    if red:
        return Stop("red check: " + ", ".join(sorted(red)))
    if not any(c.name == REQUIRED_CHECK for c in o.checks):
        return Wait(f"no '{REQUIRED_CHECK}' check on the head yet")
    pending = [c.name for c in o.checks if not c.completed]
    if pending:
        return Wait("checks still running: " + ", ".join(sorted(pending)))
    if o.codex_clean is False:
        return Stop("unresolved Codex finding")
    if o.codex_clean is None:
        return Wait("no Codex receipt yet")
    return Merge(o.head_sha)


# ---------------------------------------------------------------------------------------------------------------
# GitHub (the effects).

def gh(args: list[str]) -> Any:
    out = subprocess.run(["gh", "api", *args], capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)}: {out.stderr.strip() or out.stdout.strip()}")
    return json.loads(out.stdout) if out.stdout.strip() else None


def main_sha(repo: str) -> str:
    sha: str = gh([f"repos/{repo}/commits/main", "--jq", "{sha: .sha}"])["sha"]
    return sha


def ancestor(repo: str, older: str, newer: str) -> bool:
    status: str = gh([f"repos/{repo}/compare/{older}...{newer}"])["status"]
    return status in ("ahead", "identical")


def checks_on(repo: str, sha: str) -> tuple[Check, ...]:
    out: list[Check] = []
    page = 1
    while True:
        data = gh([f"repos/{repo}/commits/{sha}/check-runs?per_page=100&page={page}"])["check_runs"]
        out.extend(Check(c["name"], c["status"] == "completed", c["conclusion"]) for c in data)
        if len(data) < 100:
            return tuple(out)
        page += 1


def frozen_head(repo: str, number: int) -> str:
    """The change's last commit that is not a merge (a merge of `main` keeps the earlier review, K11)."""
    commits = gh([f"repos/{repo}/pulls/{number}/commits?per_page=100"])
    own = [c["sha"] for c in commits if len(c["parents"]) == 1]
    assert own, f"PR {number} has no commit of its own"
    sha: str = own[-1]
    return sha


RECEIPT_SHA: Final = re.compile(r"Reviewed commit:\*\*\s*`([0-9a-f]{7,40})`")


def codex_state(repo: str, number: int) -> bool | None:
    """Codex's verdict on the frozen head: True when its newest event is a clean receipt naming the frozen head,
    False when its newest event is a review with findings, None when it has not reviewed the frozen head yet."""
    frozen = frozen_head(repo, number)
    events: list[tuple[str, bool | None]] = []
    page = 1
    while True:
        cs = gh([f"repos/{repo}/issues/{number}/comments?per_page=100&page={page}"])
        for c in cs:
            if c["user"]["login"] == CODEX_LOGIN and "codex-review-receipt" in c["body"]:
                m = RECEIPT_SHA.search(c["body"])
                if "Didn't find any major issues" not in c["body"]:
                    events.append((c["created_at"], False))
                elif m is not None and frozen.startswith(m.group(1)):
                    events.append((c["created_at"], True))
                else:
                    events.append((c["created_at"], None))   # clean, but for an older head
        if len(cs) < 100:
            break
        page += 1
    for r in gh([f"repos/{repo}/pulls/{number}/reviews?per_page=100"]):
        if r["user"]["login"] == CODEX_LOGIN and r.get("submitted_at"):
            events.append((r["submitted_at"], False))
    if not events:
        return None
    return max(events, key=lambda e: e[0])[1]


def main_run_done(repo: str, sha: str) -> bool:
    runs = gh([f"repos/{repo}/actions/runs?head_sha={sha}&event=push&per_page=20"])["workflow_runs"]
    ci = [r for r in runs if r["name"] == "CI"]
    return bool(ci) and all(r["status"] == "completed" for r in ci)


def store_published(repo: str, sha: str) -> bool:
    tree: str = gh([f"repos/{repo}/commits/{sha}"])["commit"]["tree"]["sha"]
    out = subprocess.run([sys.executable, str(Path(__file__).with_name("store-artifact.py")), "find", "--repo", repo, "--tree", tree],
                         capture_output=True, text=True, check=False)
    return out.returncode == 0 and "found=true" in out.stdout.splitlines()


def observe(repo: str, number: int, recorded_main: str, recorded_head: str) -> Obs:
    pr = gh([f"repos/{repo}/pulls/{number}"])
    head = pr["head"]["sha"]
    m = main_sha(repo)
    behind = not ancestor(repo, m, head)
    conflict = pr.get("mergeable") is False
    return Obs(pr_open=pr["state"] == "open", main_sha=m, recorded_main=recorded_main, head_sha=head,
               recorded_head=recorded_head, behind=behind, conflict=conflict,
               store_published=behind and store_published(repo, m),
               main_run_done=behind and main_run_done(repo, m),
               checks=checks_on(repo, head), codex_clean=codex_state(repo, number))


def now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(path: str | None, entry: dict[str, Any]) -> None:
    line = json.dumps({"at": now(), **entry})
    print(line, flush=True)
    if path is not None:
        with open(path, "a", encoding="utf-8") as f:
            f.write(line + "\n")


def integrate(repo: str, number: int, dry: bool, logpath: str | None, poll: float) -> str | None:
    """Land one change; None when it landed, else the reason it stopped."""
    recorded_main = main_sha(repo)
    recorded_head: str = gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"]
    log(logpath, {"pr": number, "event": "selected", "main": recorded_main, "head": recorded_head})
    while True:
        o = observe(repo, number, recorded_main, recorded_head)
        a = decide(o)
        if isinstance(a, Stop):
            log(logpath, {"pr": number, "event": "stop", "why": a.why})
            return a.why
        if isinstance(a, Wait):
            log(logpath, {"pr": number, "event": "wait", "why": a.why})
            if dry:
                return None
            time.sleep(poll)
            continue
        if isinstance(a, Refresh):
            log(logpath, {"pr": number, "event": "refresh", "main": o.main_sha, "published": o.store_published})
            if dry:
                return None
            gh(["-X", "PUT", f"repos/{repo}/pulls/{number}/update-branch", "-f", f"expected_head_sha={o.head_sha}"])
            # Our own refresh moves the head: take the new head as recorded once GitHub shows it.
            for _ in range(60):
                time.sleep(5)
                new = gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"]
                if new != o.head_sha:
                    recorded_head = new
                    break
            else:
                return "update-branch did not move the head within five minutes"
            continue
        assert isinstance(a, Merge)
        # Recheck both commits just before merging (CLAUDE.md: recheck before merge).
        o2 = observe(repo, number, recorded_main, recorded_head)
        if decide(o2) != a:
            log(logpath, {"pr": number, "event": "recheck-changed", "decision": str(decide(o2))})
            continue
        log(logpath, {"pr": number, "event": "merge", "main": o2.main_sha, "head": a.head, "dry": dry})
        if dry:
            return None
        res = gh(["-X", "PUT", f"repos/{repo}/pulls/{number}/merge", "-f", "merge_method=merge", "-f", f"sha={a.head}"])
        log(logpath, {"pr": number, "event": "landed", "merge": res.get("sha")})
        return None


# ---------------------------------------------------------------------------------------------------------------
# Self-test (T6 and the waits).

def self_test() -> int:
    m, h = "m" * 40, "h" * 40
    green = (Check("build", True, "success"), Check(REQUIRED_CHECK, True, "success"))
    ready = Obs(True, m, m, h, h, False, False, False, False, green, True)
    assert decide(ready) == Merge(h)
    # T6 (1): behind main, no conflict: refresh once the store is published or main's run finished; else wait.
    behind = replace(ready, behind=True)
    assert isinstance(decide(behind), Wait)
    assert decide(replace(behind, store_published=True)) == Refresh()
    assert decide(replace(behind, main_run_done=True)) == Refresh()
    # ... then, refreshed (the loop records the new head), checks running, then green: merge.
    h2 = "k" * 40
    running = replace(ready, head_sha=h2, recorded_head=h2,
                      checks=(Check("build", False, None), Check(REQUIRED_CHECK, False, None)))
    assert isinstance(decide(running), Wait)
    assert isinstance(decide(replace(running, checks=())), Wait)
    assert decide(replace(running, checks=green)) == Merge(h2)
    # T6 (2): a conflict stops, even while main's run is going.
    for pub in (False, True):
        d = decide(replace(behind, conflict=True, store_published=pub))
        assert isinstance(d, Stop) and "conflict" in d.why, d
    # T6 (3): a head that moves during the run stops.
    d = decide(replace(ready, head_sha="z" * 40))
    assert isinstance(d, Stop) and "head moved" in d.why, d
    # T6 (4): a red run stops, even while other checks still run.
    red = (Check("build", True, "failure"), Check("audit", False, None), Check(REQUIRED_CHECK, False, None))
    d = decide(replace(ready, checks=red))
    assert isinstance(d, Stop) and "red check: build" == d.why, d
    d = decide(replace(ready, checks=(Check("build", True, "cancelled"), Check(REQUIRED_CHECK, True, "failure"))))
    assert isinstance(d, Stop), d
    # Codex: a finding stops; no receipt yet waits; checks first.
    d = decide(replace(ready, codex_clean=False))
    assert isinstance(d, Stop) and "Codex" in d.why
    assert isinstance(decide(replace(ready, codex_clean=None)), Wait)
    # Not open; main moved by someone else.
    assert isinstance(decide(replace(ready, pr_open=False)), Stop)
    assert isinstance(decide(replace(ready, main_sha="q" * 40)), Stop)
    # A required check missing (CI not started on the head): wait, never merge.
    assert isinstance(decide(replace(ready, checks=(Check("build", True, "success"),))), Wait)
    print("integrate: self-test passed (T6: behind main lands; conflict, moved head, red run stop)")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--log", default=None)
    ap.add_argument("--poll", type=float, default=60.0)
    ap.add_argument("prs", nargs="+", type=int)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    if len(set(args.prs)) != len(args.prs):
        print("integrate: a change is listed twice", file=sys.stderr)
        return 2
    for n in args.prs:
        why = integrate(args.repo, n, args.dry_run, args.log, args.poll)
        if why is not None:
            print(f"integrate: stopped at PR {n}: {why}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
