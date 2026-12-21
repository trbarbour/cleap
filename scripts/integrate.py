#!/usr/bin/env python3
"""Move the integration queue (step I7.4, doc/TASK-I7.md K10 to K12; doc/CHECKS.md rule 5; CLAUDE.md
"Pull request integration").

The integrator runs it with an ordered list of ready pull requests. For each in turn it:
  1. records `main`;
  0. stops first if `main`'s newest completed push run is red (K8: an incident, looked at before landing);
  2. if the change is behind `main`, waits until the store published for `main`'s tree exists (K7) or, failing
     that, until `main`'s push run for that commit has finished, unless that landing changed no Lean source or
     build file (the old rule), then merges `main` into the
     branch through GitHub's update-branch (the integrator's credentials, K12: a push made with a workflow's
     token would start no run);
  3. waits for every check on the head of the recorded pair to complete;
  4. rechecks both commits (`main` unchanged, head unchanged), every check green, Codex's last receipt on the
     change clean (K11: a conflict-free update of the branch keeps the earlier review);
  5. merges with the head pinned, and logs; then the next.
It stops and reports, exit 1, on: a conflict with `main`, a red check, an unresolved Codex finding, a head that
changed while it worked, a change that is not open, `main` moving under one change more than three times, a
landed merge whose first parent is not the tested `main` (an incident), or an API error. When `main` moves
under a change (another landing), it records the new `main` and goes on. It never merges two changes at once and never edits a
branch beyond merging `main` into it.

The decision at each step is the pure function `decide` over what was observed (`Obs`), so the rules are tested
without GitHub: `--self-test` runs T6 (a change behind `main` lands; a conflict, a head that moves, a red run
each stop with a reason) and the waits.

Usage:
    scripts/integrate.py [--repo OWNER/NAME] [--dry-run] [--log FILE] [--poll SECONDS] PR [PR ...]
    scripts/integrate.py --self-test

`--dry-run` observes and prints each decision but neither updates a branch nor merges (I8's dry run).
Needs `gh` with write access (the integrator's). Exit 0 when every listed change landed, 1 on a stop, 2 on bad
arguments, 3 at the first decision of a dry run (printed).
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
    recorded_main: str          # `main` when this change was taken from the list (or last retaken)
    main_moves: int             # how often `main` moved under this change so far
    head_sha: str
    recorded_head: str          # the head when the change was taken (moved by our own refresh only)
    behind: bool                # `main` is not an ancestor of the head
    mergeable: bool | None      # GitHub's verdict on merging `main` into the branch (None: still computing)
    store_published: bool       # an admissible store exists for `main`'s tree (K7)
    main_run_done: bool         # `main`'s push run for `main_sha` has finished
    main_run_failed: bool       # ... and did not succeed (K8: an incident)
    main_change_code: bool      # the landing that made `main_sha` changed a Lean source or build file
    checks: tuple[Check, ...]   # every check run on the head
    docs_only: bool             # the change touches only doc/** and *.md: CI skips it (paths-ignore), review alone
    codex_clean: bool | None    # Codex's last receipt on the change: clean, a finding, or none yet
    advisory: frozenset[str] = frozenset()   # checks advisory on this head (CM1 after a clean refresh), ignored


@dataclass(frozen=True)
class Refresh:
    kind: Literal["refresh"] = "refresh"


@dataclass(frozen=True)
class Wait:
    why: str
    kind: Literal["wait"] = "wait"


@dataclass(frozen=True)
class Retake:
    """`main` moved under the change (another landing, e.g. a docs-only one): record the new `main`, go on."""
    main: str
    kind: Literal["retake"] = "retake"


@dataclass(frozen=True)
class Merge:
    head: str
    kind: Literal["merge"] = "merge"


@dataclass(frozen=True)
class Stop:
    why: str
    kind: Literal["stop"] = "stop"


Action = Refresh | Wait | Retake | Merge | Stop

MAX_MAIN_MOVES: Final = 3


def decide(o: Obs) -> Action:
    """The next step for one change. Ordered so that a stop is never hidden behind a wait."""
    if not o.pr_open:
        return Stop("the change is not open")
    if o.head_sha != o.recorded_head:
        return Stop(f"the head moved from {o.recorded_head[:10]} to {o.head_sha[:10]} while it was integrated")
    if o.main_sha != o.recorded_main:
        # Another landing happened (not by this loop, which lands one at a time).
        if o.main_moves >= MAX_MAIN_MOVES:
            return Stop(f"main moved {o.main_moves + 1} times under this change")
        return Retake(o.main_sha)
    if o.main_run_failed:
        return Stop(f"incident (K8): main's push run on {o.main_sha[:10]} failed; investigate before the next landing")
    if o.behind and not o.docs_only:
        if o.mergeable is None:
            return Wait("GitHub is still computing whether the branch merges main cleanly")
        if not o.mergeable:
            return Stop("conflict with main: its own thread resolves it (a resolved conflict needs a new review)")
        if o.store_published or o.main_run_done or not o.main_change_code:
            return Refresh()
        return Wait("no store published for main's tree yet, and main's push run is still going (K7 fallback)")
    if o.docs_only:
        # The documentation fast path (CHECKS rule 5): no CI run exists; a clean textual merge and review suffice.
        if o.mergeable is None:
            return Wait("GitHub is still computing whether the branch merges main cleanly")
        if not o.mergeable:
            return Stop("conflict with main: its own thread resolves it")
        if o.codex_clean is False:
            return Stop("unresolved Codex finding")
        if o.codex_clean is None:
            return Wait("no Codex receipt yet")
        return Merge(o.head_sha)
    gating = [c for c in o.checks if c.name not in o.advisory]
    red = [c.name for c in gating if c.completed and c.conclusion not in ("success", "skipped", "neutral")]
    if red:
        return Stop("red check: " + ", ".join(sorted(red)))
    if not any(c.name == REQUIRED_CHECK for c in o.checks):
        return Wait(f"no '{REQUIRED_CHECK}' check on the head yet")
    pending = [c.name for c in gating if not c.completed]
    if pending:
        return Wait("checks still running: " + ", ".join(sorted(pending)))
    if o.codex_clean is False:
        return Stop("unresolved Codex finding")
    if o.codex_clean is None:
        return Wait("no Codex receipt yet")
    return Merge(o.head_sha)


# ---------------------------------------------------------------------------------------------------------------
# GitHub (the effects).

class ApiError(RuntimeError):
    pass


def gh(args: list[str], tries: int = 3) -> Any:
    """One `gh api` call. A read is retried on failure (transient errors); a write (`-X`) is not."""
    write = "-X" in args
    for attempt in range(1 if write else tries):
        out = subprocess.run(["gh", "api", *args], capture_output=True, text=True, check=False)
        if out.returncode == 0:
            return json.loads(out.stdout) if out.stdout.strip() else None
        if attempt + 1 < tries and not write:
            time.sleep(5 * (attempt + 1))
    raise ApiError(f"gh api {' '.join(args)}: {out.stderr.strip() or out.stdout.strip()}")


def gh_pages(path: str) -> list[Any]:
    items: list[Any] = []
    page = 1
    sep = "&" if "?" in path else "?"
    while True:
        batch = gh([f"{path}{sep}per_page=100&page={page}"])
        assert isinstance(batch, list)
        items.extend(batch)
        if len(batch) < 100:
            return items
        page += 1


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


def merge_kind(sha: str, parents: list[str]) -> str:
    """'clean' when a two-parent commit's tree is git's own conflict-free merge of its parents; 'conflict' when
    the parents conflict; 'edited' when they merge cleanly to another tree (as in merge-log.py)."""
    mt = subprocess.run(["git", "merge-tree", "--write-tree", *parents], capture_output=True, text=True,
                        check=False)
    if mt.returncode == 1:
        return "conflict"
    if mt.returncode != 0:
        raise ApiError(f"git merge-tree {parents}: {mt.stderr.strip()}")
    tree = subprocess.run(["git", "rev-parse", f"{sha}^{{tree}}"], capture_output=True, text=True,
                          check=True).stdout.strip()
    return "clean" if tree == mt.stdout.split("\n", 1)[0].strip() else "edited"


def merges_main(parent: str) -> bool:
    """Whether a merge's second parent is a commit of `main` (a refresh), not another branch."""
    r = subprocess.run(["git", "merge-base", "--is-ancestor", parent, "refs/remotes/origin/main"], capture_output=True, check=False)
    if r.returncode not in (0, 1):
        raise ApiError(f"git merge-base --is-ancestor {parent[:10]} main failed")
    return r.returncode == 0


def frozen_head(repo: str, number: int) -> str:
    return frozen_and_after(repo, number)[0]


def frozen_and_after(repo: str, number: int) -> list[str]:
    """The frozen head followed by the commits after it (each a clean merge of `main`: its second parent is on
    `main` and its tree is git's own merge): a clean Codex receipt naming any of them reviewed the frozen head's
    change (K11). A merge of another branch is a change, reviewed like any commit."""
    """The change's last commit that is not a clean merge (K11: only a conflict-free merge of `main` keeps the
    earlier review; a merge with a resolved conflict or an edit is reviewed like any other commit)."""
    fetched = subprocess.run(["git", "fetch", "-q", "origin", f"refs/pull/{number}/head",
                              "+refs/heads/main:refs/remotes/origin/main"],
                             capture_output=True, text=True, check=False)
    if fetched.returncode != 0:
        raise ApiError(f"git fetch refs/pull/{number}/head: {fetched.stderr.strip()}")
    commits = gh_pages(f"repos/{repo}/pulls/{number}/commits")
    if len(commits) >= 250:
        # The endpoint lists at most 250 commits: the history can't be shown complete, so no review is inherited.
        raise ApiError(f"PR {number} has 250 or more commits; its history can't be read whole")
    for i in range(len(commits) - 1, -1, -1):
        c = commits[i]
        parents = [p["sha"] for p in c["parents"]]
        if len(parents) != 2 or not merges_main(parents[1]) or merge_kind(c["sha"], parents) != "clean":
            return [str(x["sha"]) for x in commits[i:]]
    raise ApiError(f"PR {number} has no commit of its own")


RECEIPT_SHA: Final = re.compile(r"Reviewed commit:\*\*\s*`([0-9a-f]{7,40})`")


def codex_state(repo: str, number: int) -> bool | None:
    """Codex's verdict on the frozen head: True when its newest event is a clean receipt naming the frozen head
    or a clean merge after it, False when its newest event is a review with findings, None when it has not
    reviewed the frozen head yet."""
    eligible = frozen_and_after(repo, number)
    events: list[tuple[str, bool]] = []
    for c in gh_pages(f"repos/{repo}/issues/{number}/comments"):
        if c["user"]["login"] == CODEX_LOGIN and "codex-review-receipt" in c["body"]:
            m = RECEIPT_SHA.search(c["body"])
            if "Didn't find any major issues" not in c["body"]:
                events.append((c["created_at"], False))
            elif m is not None and any(sha.startswith(m.group(1)) for sha in eligible):
                events.append((c["created_at"], True))
            # a clean receipt for an older head says nothing about the frozen head: ignored
    for r in gh_pages(f"repos/{repo}/pulls/{number}/reviews"):
        if r["user"]["login"] == CODEX_LOGIN and r.get("submitted_at"):
            events.append((r["submitted_at"], False))
    if not events:
        return None
    return max(events, key=lambda e: e[0])[1]


def main_run(repo: str, sha: str) -> tuple[bool, bool]:
    """(done, failed) for `main`'s CI push runs on `sha`: done when every one completed; failed when one of
    those did not succeed."""
    runs = gh([f"repos/{repo}/actions/runs?head_sha={sha}&event=push&per_page=20"])["workflow_runs"]
    ci = [r for r in runs if r["name"] == "CI"]
    done = bool(ci) and all(r["status"] == "completed" for r in ci)
    return done, done and any(r["conclusion"] != "success" for r in ci)


DOC_FILE: Final = re.compile(r"(^doc/|\.md$)")


def docs_only(repo: str, number: int) -> bool:
    """Whether the change touches only files ci.yml's paths-ignore skips (doc/**, **/*.md)."""
    files = gh_pages(f"repos/{repo}/pulls/{number}/files")
    if len(files) >= 3000:
        return False   # the API lists at most 3000 files: assume code
    # A rename counts by both paths: a script renamed into doc/ still changes what CI runs.
    paths = [p for f in files for p in (f["filename"], f.get("previous_filename")) if p]
    return bool(files) and all(DOC_FILE.search(p) for p in paths)


CODE_FILE: Final = re.compile(r"(\.lean$|^lakefile\.(toml|lean)$|^lake-manifest\.json$|^lean-toolchain$)")


def main_change_code(repo: str, sha: str) -> bool:
    """Whether the commit `sha` of `main` changed a Lean source or build file against its first parent."""
    c = gh([f"repos/{repo}/commits/{sha}"])
    parent = c["parents"][0]["sha"]
    files = gh([f"repos/{repo}/compare/{parent}...{sha}"]).get("files", [])
    if len(files) >= 300:
        return True   # the compare API lists at most 300 files: assume code changed
    return any(CODE_FILE.search(f["filename"]) for f in files)


def backstop_red(repo: str) -> str | None:
    """K8: the newest completed CI push run on `main`, when it failed: an incident to look at first."""
    runs = gh([f"repos/{repo}/actions/runs?branch=main&event=push&status=completed&per_page=20"])["workflow_runs"]
    ci = [r for r in runs if r["name"] == "CI"]
    if ci and ci[0]["conclusion"] != "success":
        return f"main's newest CI push run {ci[0]['id']} on {ci[0]['head_sha'][:10]} is {ci[0]['conclusion']}"
    return None


def store_published(repo: str, sha: str) -> bool:
    tree: str = gh([f"repos/{repo}/commits/{sha}"])["commit"]["tree"]["sha"]
    out = subprocess.run([sys.executable, str(Path(__file__).with_name("store-artifact.py")), "find", "--repo", repo, "--tree", tree],
                         capture_output=True, text=True, check=False)
    return out.returncode == 0 and "found=true" in out.stdout.splitlines()


MEMO_CHECK: Final = "memo-equal"
MEMO_PATHS: Final = (".github/workflows/audit-full.yml", "scripts/audit-full.lean", "Cleap/Meta/Audit.lean")


def advisory_checks(repo: str, number: int, head: str) -> frozenset[str]:
    """CM1 (doc/CHECKS.md): the memo-equality check must pass once on the frozen head; after clean refreshes
    that bring no change to its trigger paths it is advisory on the head."""
    frozen = frozen_head(repo, number)
    if frozen == head:
        return frozenset()
    passed = any(c.name == MEMO_CHECK and c.completed and c.conclusion == "success" for c in checks_on(repo, frozen))
    if not passed:
        return frozenset()
    files = gh([f"repos/{repo}/compare/{frozen}...{head}"]).get("files", [])
    if len(files) >= 300 or any(f["filename"] in MEMO_PATHS for f in files):
        return frozenset()
    return frozenset({MEMO_CHECK})


def observe(repo: str, number: int, recorded_main: str, recorded_head: str, moves: int) -> Obs:
    pr = gh([f"repos/{repo}/pulls/{number}"])
    head = pr["head"]["sha"]
    m = main_sha(repo)
    behind = not ancestor(repo, m, head)
    done, failed = main_run(repo, m)
    return Obs(pr_open=pr["state"] == "open", main_sha=m, recorded_main=recorded_main, main_moves=moves,
               head_sha=head, recorded_head=recorded_head, behind=behind, mergeable=pr.get("mergeable"),
               store_published=behind and store_published(repo, m),
               main_run_done=done, main_run_failed=failed,
               main_change_code=(not behind) or main_change_code(repo, m),
               checks=checks_on(repo, head), docs_only=docs_only(repo, number),
               advisory=advisory_checks(repo, number, head),
               codex_clean=codex_state(repo, number))


def now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(path: str | None, entry: dict[str, Any]) -> None:
    line = json.dumps({"at": now(), **entry})
    print(line, flush=True)
    if path is not None:
        with open(path, "a", encoding="utf-8") as f:
            f.write(line + "\n")


Outcome = Literal["landed", "would-act", "stopped"]


def integrate(repo: str, number: int, dry: bool, logpath: str | None, poll: float) -> tuple[Outcome, str]:
    """Land one change. Returns ("landed", merge sha), ("would-act", the decision) in a dry run, or
    ("stopped", reason). API errors become a stop with their message (N6: report, never a traceback)."""
    try:
        return _integrate(repo, number, dry, logpath, poll)
    except (ApiError, KeyError, TypeError, subprocess.CalledProcessError) as e:
        why = f"error: {str(e)[:400]}"
        log(logpath, {"pr": number, "event": "stop", "why": why})
        return "stopped", why


def _integrate(repo: str, number: int, dry: bool, logpath: str | None, poll: float) -> tuple[Outcome, str]:
    red = backstop_red(repo)
    if red is not None:
        log(logpath, {"pr": number, "event": "stop", "why": red})
        return "stopped", f"incident (K8): {red}"
    recorded_main = main_sha(repo)
    recorded_head: str = gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"]
    moves = 0
    log(logpath, {"pr": number, "event": "selected", "main": recorded_main, "head": recorded_head})
    while True:
        o = observe(repo, number, recorded_main, recorded_head, moves)
        a = decide(o)
        log(logpath, {"pr": number, "event": a.kind, "decision": str(a), "main": o.main_sha, "head": o.head_sha})
        if isinstance(a, Stop):
            return "stopped", a.why
        if dry:
            return "would-act", str(a)
        if isinstance(a, Wait):
            time.sleep(poll)
            continue
        if isinstance(a, Retake):
            recorded_main, moves = a.main, moves + 1
            continue
        if isinstance(a, Refresh):
            gh(["-X", "PUT", f"repos/{repo}/pulls/{number}/update-branch", "-f", f"expected_head_sha={o.head_sha}"])
            # Our own refresh moves the head: take the new head as recorded once GitHub shows it.
            for _ in range(60):
                time.sleep(5)
                new = gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"]
                if new != o.head_sha:
                    # Accept only our own refresh: a merge whose parents are the old head and the recorded main.
                    parents = [p["sha"] for p in gh([f"repos/{repo}/commits/{new}"])["parents"]]
                    if parents != [o.head_sha, o.main_sha]:
                        return "stopped", (f"the head moved to {new[:10]}, which is not the refresh of "
                                           f"{o.head_sha[:10]} with main {o.main_sha[:10]}")
                    recorded_head = new
                    break
            else:
                return "stopped", "update-branch did not move the head within five minutes"
            continue
        assert isinstance(a, Merge)
        # Recheck both commits just before merging (CLAUDE.md: recheck before merge).
        o2 = observe(repo, number, recorded_main, recorded_head, moves)
        if decide(o2) != a:
            continue
        res = gh(["-X", "PUT", f"repos/{repo}/pulls/{number}/merge", "-f", "merge_method=merge", "-f", f"sha={a.head}"])
        merge_sha: str = res["sha"]
        # D2 (N1): the head was pinned; the base is checked after the fact: the merge's first parent must be the
        # recorded main, else main moved between the recheck and the merge, and the landed pair went untested.
        first_parent = gh([f"repos/{repo}/commits/{merge_sha}"])["parents"][0]["sha"]
        log(logpath, {"pr": number, "event": "landed", "merge": merge_sha, "first_parent": first_parent})
        if first_parent != recorded_main:
            return "stopped", (f"incident (N1): landed as {merge_sha[:10]} on {first_parent[:10]}, "
                               f"not on the tested main {recorded_main[:10]}")
        return "landed", merge_sha


# ---------------------------------------------------------------------------------------------------------------
# Self-test (T6 and the waits).

def self_test() -> int:
    m, h = "m" * 40, "h" * 40
    green = (Check("build", True, "success"), Check(REQUIRED_CHECK, True, "success"))
    ready = Obs(pr_open=True, main_sha=m, recorded_main=m, main_moves=0, head_sha=h, recorded_head=h,
                behind=False, mergeable=True, store_published=False, main_run_done=False, main_run_failed=False,
                main_change_code=True, checks=green, docs_only=False, codex_clean=True)
    assert decide(ready) == Merge(h)
    # T6 (1): behind main, no conflict: refresh once the store is published or main's run finished; else wait.
    behind = replace(ready, behind=True)
    assert isinstance(decide(behind), Wait)
    assert decide(replace(behind, store_published=True)) == Refresh()
    assert decide(replace(behind, main_run_done=True)) == Refresh()
    assert decide(replace(behind, main_change_code=False)) == Refresh()   # the landing changed no code
    assert isinstance(decide(replace(behind, mergeable=None, store_published=True)), Wait)
    # ... then, refreshed (the loop records the new head), checks running, then green: merge.
    h2 = "k" * 40
    running = replace(ready, head_sha=h2, recorded_head=h2,
                      checks=(Check("build", False, None), Check(REQUIRED_CHECK, False, None)))
    assert isinstance(decide(running), Wait)
    assert isinstance(decide(replace(running, checks=())), Wait)
    assert decide(replace(running, checks=green)) == Merge(h2)
    # T6 (2): a conflict stops, even while main's run is going.
    for pub in (False, True):
        d = decide(replace(behind, mergeable=False, store_published=pub))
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
    # K8: main's push run failed: stop, whatever else holds.
    d = decide(replace(behind, main_run_done=True, main_run_failed=True))
    assert isinstance(d, Stop) and "K8" in d.why, d
    # The documentation fast path: no checks, behind main: merge on review; a finding stops; a conflict stops.
    doc = replace(ready, behind=True, checks=(), docs_only=True)
    assert decide(doc) == Merge(h)
    assert isinstance(decide(replace(doc, codex_clean=False)), Stop)
    assert isinstance(decide(replace(doc, mergeable=False)), Stop)
    assert isinstance(decide(replace(doc, codex_clean=None)), Wait)
    # CM1: an advisory memo check after a clean refresh neither holds nor stops the landing.
    memo_run = green + (Check(MEMO_CHECK, False, None),)
    assert isinstance(decide(replace(ready, checks=memo_run)), Wait)
    assert decide(replace(ready, checks=memo_run, advisory=frozenset({MEMO_CHECK}))) == Merge(h)
    memo_red = green + (Check(MEMO_CHECK, True, "failure"),)
    assert isinstance(decide(replace(ready, checks=memo_red)), Stop)
    assert decide(replace(ready, checks=memo_red, advisory=frozenset({MEMO_CHECK}))) == Merge(h)
    # Not open; main moved by someone else.
    assert isinstance(decide(replace(ready, pr_open=False)), Stop)
    assert decide(replace(ready, main_sha="q" * 40)) == Retake("q" * 40)
    assert isinstance(decide(replace(ready, main_sha="q" * 40, main_moves=MAX_MAIN_MOVES)), Stop)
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
        outcome, detail = integrate(args.repo, n, args.dry_run, args.log, args.poll)
        if outcome == "stopped":
            print(f"integrate: stopped at PR {n}: {detail}", file=sys.stderr)
            return 1
        if outcome == "would-act":
            print(f"integrate: dry run, PR {n}: {detail}")
            return 3
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
