#!/usr/bin/env python3
"""Move the integration queue (step I7.4, doc/TASK-I7.md K10 to K12; doc/CHECKS.md rule 5; CLAUDE.md
"Pull request integration").

The integrator runs it with an ordered list of ready pull requests. For each in turn it:
  1. records `main`;
  0. stops first if `main`'s own run is red on any landed commit, not only the newest, unless a resolution is recorded
     (K8 and step I12, L1 to L4: scripts/main_checks.py); one with no verdict yet is listed with its age;
  2. if the change is behind `main`, waits until the store published for `main`'s tree exists (K7) or, failing
     that, until `main`'s push run for that commit has finished, unless that landing changed no Lean source or
     build file (the old rule), then merges `main` into the
     branch through GitHub's update-branch (the integrator's credentials, K12: a push made with a workflow's
     token would start no run);
  3. waits for every check on the head of the recorded pair to complete;
  4. rechecks both commits (`main` unchanged, head unchanged), every check green, Codex's last receipt on the
     change clean (K11: a conflict-free update of the branch keeps the earlier review). The look is made again when a
     read in it had to wait for GitHub, or when the head or `main`, read once more at its end, moved (I13 Q1);
  5. merges with the head pinned, and logs; then the next. A merge request without an answer is not repeated before the
     pull request shows that nothing was merged (I13 Q3).
It stops and reports, exit 1, on: a conflict with `main`, a red check, an unresolved Codex finding, a head that
changed while it worked, a change that is not open, `main` moving under one change more than three times, a
landed merge whose first parent is not the tested `main` (an incident), or an API error. When `main` moves
under a change (another landing), it records the new `main` and goes on. It never merges two changes at once and never
edits a branch beyond merging `main` into it. Where the only conflicts with `main` are in files that `lake exe inventory
--write` writes, it merges locally, runs that command and pushes the merge (I10 K6; needs `lake` on the PATH); such a
merge keeps the earlier review when it differs from git's only in those files and the command changes nothing more.

The decision at each step is the pure function `decide` over what was observed (`Obs`), so the rules are tested
without GitHub: `--self-test` runs T6 (a change behind `main` lands; a conflict, a head that moves, a red run
each stop with a reason) and the waits.

Usage:
    scripts/integrate.py [--repo OWNER/NAME] [--dry-run] [--log FILE] [--poll SECONDS] [--ready] [--shadow]
                         [--ahead PR:REASON ...] [--blocked PR:BY ...] PR [PR ...]
    scripts/integrate.py cancel-superseded [--dry-run] PR
    scripts/integrate.py --self-test
    scripts/integrate.py candidate [--repo R] [--read TIP [--land]] [--log FILE] [--poll S] PR_A PR_B
    scripts/integrate.py candidate-history --since DATE --until DATE

The order (step I11, doc/TASK-I11.md K3; the rules are `pick` in scripts/integration_record.py). With `--ready` the
script lands the oldest ready change of the list first; without it, the list's order is kept. Either way a change that
goes before an older one that is ready and not blocked overtakes it, which is written in the older one's record; the
second overtake of one change stops the queue. When it is chosen, the oldest change passed over gets an estimate in its
record: what is left of its 45 minutes, and when it would land; an overtake that would use them up needs a reason (I13 Q5,
Q6). `--ahead` names a change that others depend on, with the reason;
`--blocked` one that must wait: where that is for another change, it is noted in the record at once, ready or not, and
its end too (step I12, L10). When a change becomes ready is written once in a comment of its pull request, its
integration record (K1), which scripts/merge-log.py reads too. `--shadow` (K6): while the front change's checks run,
the next change is built on top of it on a branch `shadow/...`; that change's own run may take the build (CB3 of doc/CHECKS.md). `cancel-superseded` (K9)
cancels the runs on a change's replaced heads that no review and no required check refers to.

`candidate` (step I8, doc/TASK-I8.md): two reviewed changes tested once as one candidate. Without `--read` it builds
the candidate locally, checks B1/B2 on it and prints its diff (exit 4); with `--read TIP` it runs the candidate's
gates on a pull request of its own and stops at the verdict (exit 3: would land; 5: discarded, integrate each alone);
`--land` is refused: Tim parked the trial on 21 December (doc/TASK-I10.md K10); the landing code stays for a reopening. It needs
scripts/rebuild-sets.py (step I9). `candidate-history` is T1: B1/B2 on each pair of consecutive landings.

`--dry-run` observes and prints each decision but neither updates a branch nor merges (I8's dry run).
Needs `gh` with write access (the integrator's). Exit 0 when every listed change landed, 1 on a stop, 2 on bad
arguments, 3 at the first decision of a dry run (printed).
"""
from __future__ import annotations

import argparse
import contextlib
import functools
import io
import itertools
import fnmatch
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from dataclasses import dataclass, replace
from datetime import datetime, timedelta, timezone
from collections.abc import Callable, Iterator
from typing import Any, Final, Literal

import change_routes   # which checks a change needs, by its paths (CA0)
import integration_record as record
import main_checks   # `main`'s own check of each landed commit (I12 L1 to L4)
from integration_record import Receipt   # the record of a change, and the pure rules on it (I11 K1 to K3)

CODEX_LOGIN: Final = "chatgpt-codex-connector[bot]"
REQUIRED_CHECK: Final = "all green"
BATCH_PREFIX: Final = "claude/batch-"   # the branch of a batch of the pilot (scripts/batch_pilot.py); never a change of its own
BATCH_BRANCH: Final = re.compile(re.escape(BATCH_PREFIX) + r"[0-9a-f]{16}")   # with the candidate's key


def is_batch_branch(ref: str) -> bool:
    """Whether the pilot made this branch. A person's or thread's branch may begin alike (`claude/batch-of-two`, PR 655,
    which the pilot closed twice and `look` left out of the queue), so the key must be there, whole."""
    return BATCH_BRANCH.fullmatch(ref) is not None


# ---------------------------------------------------------------------------------------------------------------
# What is observed, and the decision (pure).

@dataclass(frozen=True)
class Check:
    name: str
    completed: bool
    conclusion: str | None
    completed_at: datetime | None = None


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
    main_red: str | None        # the landed commits that `main`'s own run failed on, unresolved (K8, L3: an incident)
    main_change_code: bool      # the landing that made `main_sha` changed a Lean source or build file
    checks: tuple[Check, ...]   # every check run on the head
    docs_only: bool             # the change touches documentation only: CI skips every suite (CD1), so a refresh waits for no store
    codex_clean: bool | None    # Codex's last receipt on the change: clean, a finding, or none yet
    generated_conflict: bool = False         # not mergeable, but every file that git finds in conflict, if any, is generated (I10 K6)
    advisory: frozenset[str] = frozenset()   # checks advisory on this head (CM1 after a clean refresh), ignored


@dataclass(frozen=True)
class Refresh:
    kind: Literal["refresh"] = "refresh"


@dataclass(frozen=True)
class Regenerate:
    """Refresh a change whose only conflicts with `main` are in generated files (I10 K6; doc/CHECKS.md rule 5)."""
    kind: Literal["regenerate"] = "regenerate"


@dataclass(frozen=True)
class Wait:
    why: str
    for_main: bool = False      # the wait is for `main`'s own run (I11 K2: counted only then)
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


Action = Refresh | Regenerate | Wait | Retake | Merge | Stop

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
    if o.main_red is not None:
        return Stop(f"incident (K8): {o.main_red}; investigate before the next landing")
    if o.behind:                    # GitHub refuses a head that doesn't contain main's tip, documentation too (since 25 December)
        if o.mergeable is None:
            return Wait("GitHub is still computing whether the branch merges main cleanly")
        if not o.mergeable and not o.generated_conflict:
            return Stop("conflict with main: its own thread resolves it (a resolved conflict needs a new review)")
        if o.docs_only:
            # The documentation fast path (CHECKS rule 5, CD1): its Lean jobs are skipped, so no store is waited for.
            return Refresh() if o.mergeable else Regenerate()
        if o.store_published or o.main_run_done or not o.main_change_code:
            return Refresh() if o.mergeable else Regenerate()
        return Wait("no store published for main's tree yet, and main's push run is still going (K7 fallback)",
                    for_main=True)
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


class DoesNotMerge(ApiError):
    """Two changes conflict in their text (`build_candidate`)."""


def gh(args: list[str]) -> Any:
    """One `gh api` call. A read is retried on failure, for longer while GitHub is down; a write (`-X`) is not."""
    attempt = 0
    while True:
        out = subprocess.run(["gh", "api", *args], capture_output=True, text=True, check=False)
        if out.returncode == 0:
            return json.loads(out.stdout) if out.stdout.strip() else None
        wait = None if "-X" in args else main_checks.read_again(attempt, out.stderr)
        if wait is None:
            raise ApiError(f"gh api {' '.join(args)}: {out.stderr.strip() or out.stdout.strip()}")
        main_checks.pause(wait)
        attempt += 1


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


def gh_pages_of(path: str, key: str) -> list[Any]:
    """The newest hundred items of a list that the API wraps in an object."""
    data = gh([f"{path}{'&' if '?' in path else '?'}per_page=100"])[key]
    assert isinstance(data, list)
    return data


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
        out.extend(Check(c["name"], c["status"] == "completed", c["conclusion"],
                         record.parse_time(c["completed_at"]) if c.get("completed_at") else None) for c in data)
        if len(data) < 100:
            return tuple(out)
        page += 1


# Until step I43 `lake exe inventory --write` wrote three files that were in git. What follows about generated files is for the
# commits of that time; the tool of a later tree lists none.
#
# GitHub's merge ignores .gitattributes merge drivers (`merge=union` on those files, I4a), so a merge is classified as GitHub sees it: with no attributes (the empty tree as attribute source).
EMPTY_TREE: Final = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
GITHUB_MERGE: Final = ("--attr-source", EMPTY_TREE)

# How a merge of `main` into a branch relates to git's own merge of its parents. "clean": equal to it.
# "regenerated" (I10 K6; Tim, 21 December): differs only in files `lake exe inventory --write` writes, and running
# that command on the merged tree changes nothing. Both keep the earlier review. "conflict", "edited": any other.
MergeKind = Literal["clean", "regenerated", "conflict", "edited"]
REVIEW_KEPT: Final[tuple[MergeKind, ...]] = ("clean", "regenerated")


@dataclass(frozen=True)
class TextMerge:
    """GitHub's merge of two commits: its tree (conflict markers included) and the conflicted paths."""
    tree: str
    conflicted: frozenset[str]


def text_merge(parents: list[str], cwd: str | None = None) -> TextMerge:
    mt = subprocess.run(["git", *GITHUB_MERGE, "merge-tree", "--write-tree", "--name-only", "--no-messages", "-z", *parents],
                        capture_output=True, text=True, check=False, cwd=cwd)
    if mt.returncode not in (0, 1):
        raise ApiError(f"git merge-tree {parents}: {mt.stderr.strip()}")
    tree, *paths = [x for x in mt.stdout.split("\0") if x]
    assert (mt.returncode == 1) == bool(paths), "git merge-tree: exit code and conflicted paths disagree"
    return TextMerge(tree, frozenset(paths))


def tree_diff(a: str, b: str, cwd: str | None = None) -> frozenset[str]:
    out = subprocess.run(["git", "diff-tree", "-r", "-z", "--no-renames", "--name-only", a, b], capture_output=True,
                         text=True, check=False, cwd=cwd)
    if out.returncode != 0:
        raise ApiError(f"git diff-tree {a} {b}: {out.stderr.strip()}")
    return frozenset(x for x in out.stdout.split("\0") if x)


def classify_merge(merge: TextMerge, differs: frozenset[str], regenerated: Callable[[frozenset[str]], bool]) -> MergeKind:
    """Pure but for `regenerated`, which says of the paths a merge conflicts or differs in whether K6's two
    conditions hold. A conflicted path counts even where the commit kept git's version of it (a file changed on one
    side and deleted on the other leaves no difference)."""
    if not merge.conflicted and not differs:
        return "clean"
    if regenerated(merge.conflicted | differs):
        return "regenerated"
    return "conflict" if merge.conflicted else "edited"


class Tool:
    """`lake exe inventory` of a checked-out tree: the files it generates, whether its generated files are up to
    date, and rewriting them. A class so that the self-test can put a stand-in (its job has no Lean)."""

    def __init__(self, command: tuple[str, ...] = ("lake", "-q", "exe", "inventory")) -> None:
        self.command = command

    def run(self, tree: str, *args: str) -> subprocess.CompletedProcess[str]:
        try:
            return subprocess.run([*self.command, *args], capture_output=True, text=True, check=False, cwd=tree)
        except FileNotFoundError as e:
            raise ApiError(f"{self.command[0]} is not on the PATH: the generated files can't be checked (I10 K6)") from e

    def generated(self, tree: str) -> frozenset[str]:
        out = self.run(tree, "--list-generated")
        paths = frozenset(out.stdout.splitlines())   # none since step I43, by which the build writes the lists
        if out.returncode != 0:
            raise ApiError(f"inventory --list-generated: exit {out.returncode}: {out.stderr.strip()[-300:]}")
        return paths

    def write(self, tree: str) -> str | None:
        """Rewrites the generated files; None, or why the tree doesn't conform."""
        out = self.run(tree, "--write")
        return None if out.returncode == 0 else (out.stderr.strip() or out.stdout.strip())[-600:]


INVENTORY: Final = Tool()


@contextlib.contextmanager
def checkout(sha: str) -> Iterator[str]:
    """A temporary detached worktree of `sha`."""
    with tempfile.TemporaryDirectory(prefix="integrate-") as d:
        path = os.path.join(d, "tree")
        git("worktree", "add", "-q", "--detach", path, sha)
        try:
            yield path
        finally:
            subprocess.run(["git", "worktree", "remove", "--force", path], capture_output=True, check=False)


def is_regenerated(sha: str, paths: frozenset[str], tool: Tool = INVENTORY) -> bool:
    """K6's two conditions on the commit `sha`, which differs from git's merge (or conflicted) in `paths`: each is a
    file the command of that very tree writes, and running the command there succeeds and changes nothing."""
    if not all(p.endswith(".lean") for p in paths):
        return False   # the command writes Lean modules only: spare the build
    try:
        with checkout(sha) as tree:
            if not paths <= tool.generated(tree):
                return False
            return tool.write(tree) is None and git("status", "--porcelain", cwd=tree) == ""
    except ApiError as e:   # no `lake`, or a tree from before step I10: not shown, so a new review
        print(f"integrate: {sha[:10]} not shown to be a regenerated merge: {e}", file=sys.stderr)
        return False


def in_this_repository(repo: str, pr: dict[str, Any]) -> bool:
    """Whether the pull request's branch is in `repo` (not a fork's, nor a deleted fork's)."""
    head_repo = pr["head"]["repo"]
    return head_repo is not None and bool(head_repo["full_name"] == repo)


def merge_kind(sha: str, parents: list[str], trusted: bool) -> MergeKind:
    """How the two-parent commit `sha` relates to GitHub's merge of its parents. `trusted`: the branch is in this
    repository (`in_this_repository`); the check of a regenerated merge runs that tree's own tool, so it isn't run for
    a fork's, even one that landed. It has no default: each caller must say."""
    return _merge_kind(sha, tuple(parents), trusted)


@functools.lru_cache(maxsize=None)
def _merge_kind(sha: str, parents: tuple[str, ...], trusted: bool) -> MergeKind:
    merge = text_merge(list(parents))
    return classify_merge(merge, tree_diff(merge.tree, f"{sha}^{{tree}}"),
                          lambda paths: trusted and is_regenerated(sha, paths))


@functools.lru_cache(maxsize=None)
def generated_on(main: str, tool: Tool = INVENTORY) -> frozenset[str]:
    """The files that `main`'s tool generates. Kept by commit: the queue asks for each waiting change with such a conflict,
    and each answer needs a checkout and a build of the tool, 10 seconds (step I34). A failure is an exception, not kept."""
    with checkout(main) as tree:
        return tool.generated(tree)


@functools.lru_cache(maxsize=None)
def generated_conflict(main: str, head: str, tool: Tool = INVENTORY) -> bool:
    """Whether merging `main` into `head`, which GitHub calls a conflict, conflicts only in files that `main`'s tool generates, or
    not at all. The latter happens with several common ancestors: git merges those into one first, and GitHub doesn't (PR 532,
    whose branch held an older head of a change that had landed after a refresh). `regenerate` then makes git's own merge."""
    conflicted = text_merge([head, main]).conflicted
    if not conflicted:
        return True
    if not all(p.endswith(".lean") for p in conflicted):
        return False
    return conflicted <= generated_on(main, tool)


def regenerate(main: str, head: str, branch: str, tool: Tool = INVENTORY, cwd: str | None = None) -> str:
    """The refresh of doc/CHECKS.md rule 5 for a conflict in generated files only: a merge of `main` into `head`
    (parents: head, main) whose generated files the tool wrote. Returns the commit, not pushed. Raises ApiError when
    another file conflicts, the merged tree doesn't conform, or the tool changed anything else."""
    with checkout(head) as tree:
        # The union merge of .gitattributes, so that the tool builds; its result is then overwritten.
        merged = subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", main], capture_output=True, text=True,
                                check=False, cwd=tree, env={**os.environ, **CANDIDATE_IDENTITY})
        left = [p for p in git("diff", "--name-only", "--diff-filter=U", cwd=tree).splitlines() if p]
        if left:
            raise ApiError(f"merging main leaves conflicts in {left}")
        if merged.returncode != 0 or git("rev-parse", "MERGE_HEAD", cwd=tree) != main:
            raise ApiError(f"git merge did not start a merge of main: {merged.stderr.strip()[:300]}")
        why = tool.write(tree)
        if why is not None:
            raise ApiError(f"the merged tree does not conform: {why}")
        changed = frozenset(p for p in git("diff", "--name-only", cwd=tree).splitlines() if p)
        extra = [p for p in git("ls-files", "--others", "--exclude-standard", cwd=tree).splitlines() if p]
        if extra or not changed <= tool.generated(tree):
            raise ApiError(f"the tool changed files it does not list: {sorted(changed)} {extra}")
        git("add", "-u", cwd=tree)
        git("commit", "-q", "-m", f"Merge branch 'main' into {branch}\n\nRefreshed by scripts/integrate.py: the "
            "generated files are rewritten by `lake exe inventory --write` (doc/CHECKS.md rule 5, I10 K6).",
            env=CANDIDATE_IDENTITY, cwd=tree)
        new = git("rev-parse", "HEAD", cwd=tree)
    assert git("rev-parse", f"{new}^1", f"{new}^2").split() == [head, main], "the refresh has other parents"
    return new


def merges_main(parent: str) -> bool:
    """Whether a merge's second parent is a commit of `main` (a refresh), not another branch."""
    r = subprocess.run(["git", "merge-base", "--is-ancestor", parent, "refs/remotes/origin/main"], capture_output=True, check=False)
    if r.returncode not in (0, 1):
        raise ApiError(f"git merge-base --is-ancestor {parent[:10]} main failed")
    return r.returncode == 0


def frozen_head(repo: str, number: int) -> str:
    return frozen_and_after(repo, number)[0]


def frozen_and_after(repo: str, number: int) -> list[str]:
    """The frozen head, which is the change's last commit that is not a refresh keeping the review, followed by the
    commits after it. A refresh keeps the review (K11, I10 K6) when its second parent is on `main` and it is git's own
    merge, or differs from it only in generated files that the tool gives again. A clean Codex receipt naming any of
    these commits reviewed the frozen head's change. A merge of another branch, or one with another conflict resolved
    or an edit, is a change, reviewed like any commit."""
    fetched = subprocess.run(["git", "fetch", "-q", "origin", f"refs/pull/{number}/head",
                              "+refs/heads/main:refs/remotes/origin/main"],
                             capture_output=True, text=True, check=False)
    if fetched.returncode != 0:
        raise ApiError(f"git fetch refs/pull/{number}/head: {fetched.stderr.strip()}")
    trusted = in_this_repository(repo, gh([f"repos/{repo}/pulls/{number}"]))
    commits = gh_pages(f"repos/{repo}/pulls/{number}/commits")
    if len(commits) >= 250:
        # The endpoint lists at most 250 commits: the history can't be shown complete, so no review is inherited.
        raise ApiError(f"PR {number} has 250 or more commits; its history can't be read whole")
    for i in range(len(commits) - 1, -1, -1):
        c = commits[i]
        parents = [p["sha"] for p in c["parents"]]
        if len(parents) != 2 or not merges_main(parents[1]) or \
                merge_kind(c["sha"], parents, trusted) not in REVIEW_KEPT:
            return [str(x["sha"]) for x in commits[i:]]
    raise ApiError(f"PR {number} has no commit of its own")


RECEIPT_SHA: Final = re.compile(r"Reviewed commit:\*\*\s*`([0-9a-f]{7,40})`")
SUMMARY_STATE: Final = re.compile(r"<!-- codex-review-state:v1 (.*?) -->", re.S)


def codex_summary(body: str) -> tuple[str, bool] | None:
    """Codex's newer form: one summary comment, edited in place, whose state names the commit its last completed
    code review was on and whether that review had any finding. (commit, clean), or None when the comment holds
    no completed review. A review on a pull request's opening posts no receipt, only this state and a reaction.
    On 22 December `has_any_findings` stayed true after a clean review of a later commit, all threads being resolved (PR
    308, twice; not so on earlier changes). With `has_unresolved_findings` false such a state is no verdict, neither
    way: None, so that only a receipt that says so makes the review clean, and a review with findings still counts."""
    m = SUMMARY_STATE.search(body)
    if m is None:
        return None
    try:
        state = json.loads(m.group(1).replace("&#123;", "{").replace("&#125;", "}"))["code_review"]
    except (ValueError, KeyError, TypeError):
        return None
    sha, any_findings = state.get("commit_sha"), state.get("has_any_findings")
    if state.get("status") != "completed" or not isinstance(sha, str) or not isinstance(any_findings, bool):
        return None
    if any_findings and state.get("has_unresolved_findings") is False:
        return None
    return sha, not any_findings


def codex_receipts(repo: str, number: int) -> list[Receipt]:
    """Every verdict of Codex on the change: a receipt ("Reviewed commit: `sha`", clean or not), the state of its
    summary comment (timed by its last edit), and each review with findings."""
    out: list[Receipt] = []
    for c in gh_pages(f"repos/{repo}/issues/{number}/comments"):
        if c["user"]["login"] != CODEX_LOGIN:
            continue
        body: str = c["body"]
        if "codex-review-receipt" in body:
            m = RECEIPT_SHA.search(body)
            out.append(Receipt(record.parse_time(c["created_at"]), None if m is None else m.group(1),
                               "Didn't find any major issues" in body, c["html_url"]))
        else:
            summary = codex_summary(body)
            if summary is not None:
                out.append(Receipt(record.parse_time(c["updated_at"]), summary[0], summary[1], c["html_url"]))
    for r in gh_pages(f"repos/{repo}/pulls/{number}/reviews"):
        if r["user"]["login"] == CODEX_LOGIN and r.get("submitted_at"):
            out.append(Receipt(record.parse_time(r["submitted_at"]), r.get("commit_id"), False, r["html_url"]))
    return sorted(out, key=lambda r: r.at)


def codex_state(repo: str, number: int) -> bool | None:
    """Codex's verdict on the frozen head: True when its newest event is a clean receipt naming the frozen head
    or a clean merge after it, False when its newest event is a review with findings, None when it has not
    reviewed the frozen head yet."""
    events = record.review_events(codex_receipts(repo, number), frozen_and_after(repo, number))
    return events[-1].clean if events else None


# ---------------------------------------------------------------------------------------------------------------
# The change's record (I11 K1): one comment of the integrator's on the pull request.

def load_record(repo: str, number: int) -> tuple[int | None, tuple[record.Event, ...]]:
    """The record's comment and its events. Only a comment by the repository's owner, as whom the integrator writes,
    is a record: anyone may comment on a public repository."""
    for c in gh_pages(f"repos/{repo}/issues/{number}/comments"):
        if c["author_association"] == "OWNER" and c["body"].startswith(record.MARK):
            try:
                events = record.parse(c["body"].replace("\r\n", "\n"))
            except record.RecordError as e:
                raise ApiError(f"PR {number}: comment {c['id']}: {e}") from e
            assert events is not None
            return int(c["id"]), events
    return None, ()


def save_record(repo: str, number: int, comment: int | None, events: tuple[record.Event, ...]) -> int:
    """Writes the record; returns its comment. The integrator is its one writer (CLAUDE.md: a single integrator)."""
    body = f"body={record.render(events)}"
    if comment is None:
        return int(gh(["-X", "POST", f"repos/{repo}/issues/{number}/comments", "-f", body])["id"])
    gh(["-X", "PATCH", f"repos/{repo}/issues/comments/{comment}", "-f", body])
    return comment


def required_passed(checks: tuple[Check, ...], advisory: frozenset[str]) -> datetime | None:
    """When the last required check on a head passed; None while one is missing, going or red. Before step I7 there was
    no `all green`, and the one job `build` was the verdict (merge-log.py reads such changes)."""
    gating = [c for c in checks if c.name not in advisory]
    present = {c.name for c in checks}
    if not (REQUIRED_CHECK in present or ("build" in present and "scripts" not in present)):
        return None
    times = [c.completed_at for c in gating if c.conclusion in ("success", "skipped", "neutral") and c.completed]
    known = [t for t in times if t is not None]
    return max(known) if len(known) == len(gating) else None


def undrafted_at(repo: str, number: int) -> datetime | None:
    """When the change last left draft; None when it never was one."""
    return max((record.parse_time(e["created_at"]) for e in gh_pages(f"repos/{repo}/issues/{number}/events")
                if e["event"] == "ready_for_review"), default=None)


def readiness(repo: str, number: int, segment: list[str], trusted: bool, until: datetime | None = None) -> record.Ready | None:
    """K1, from GitHub: when the change became ready, or None. `segment`: `frozen_and_after`; `trusted`: as for
    `merge_kind`."""
    tested: list[record.Tested] = []
    for i, sha in enumerate(segment):
        checks = checks_on(repo, sha)
        passed = required_passed(checks, advisory_checks(repo, number, sha, segment[0]))
        kind: record.Carries = "same head"
        if i > 0:
            parents = git("rev-parse", f"{sha}^1", f"{sha}^2").split()
            kind = "regenerated refresh" if merge_kind(sha, parents, trusted) == "regenerated" else "clean refresh"
        tested.append(record.Tested(sha, kind, passed, tuple(c.name for c in checks if c.conclusion == "success")))
    return record.ready_event(tested, codex_receipts(repo, number), datetime.now(timezone.utc),
                              undrafted_at(repo, number), until)


def main_run_done(repo: str, sha: str) -> bool:
    """Whether every CI push run of `main` on `sha` has completed."""
    runs = gh([f"repos/{repo}/actions/runs?head_sha={sha}&event=push&per_page=20"])["workflow_runs"]
    ci = [r for r in runs if r["name"] == "CI"]
    return bool(ci) and all(r["status"] == "completed" for r in ci)


def changed_paths(repo: str, number: int) -> frozenset[str] | None:
    """The paths that a change touches, a rename by both; None when the API may not have listed them all (it stops at
    3000 files)."""
    files = gh_pages(f"repos/{repo}/pulls/{number}/files")
    if len(files) >= 3000 or len(files) != gh([f"repos/{repo}/pulls/{number}"])["changed_files"]:
        return None
    return frozenset(p for f in files for p in (f["filename"], f.get("previous_filename")) if p)


def docs_only(repo: str, number: int) -> bool:
    """Whether the change is documentation only, by the one policy (scripts/change_routes.py, which ci.yml reads too).
    Any other change is tested on the current `main` before it lands, an Agda one included."""
    return not change_routes.needs_integration(changed_paths(repo, number))


def builds_lean(repo: str, number: int) -> bool:
    """Whether CI builds the Lean tree for the change, so that there is a store to share (K6)."""
    return change_routes.suites(changed_paths(repo, number)).lean


CODE_FILE: Final = re.compile(r"(\.lean$|^lakefile\.(toml|lean)$|^lake-manifest\.json$|^lean-toolchain$)")


def main_change_code(repo: str, sha: str) -> bool:
    """Whether the commit `sha` of `main` changed a Lean source or build file against its first parent."""
    c = gh([f"repos/{repo}/commits/{sha}"])
    parent = c["parents"][0]["sha"]
    files = gh([f"repos/{repo}/compare/{parent}...{sha}"]).get("files", [])
    if len(files) >= 300:
        return True   # the compare API lists at most 300 files: assume code changed
    return any(CODE_FILE.search(f["filename"]) for f in files)


WATCHES: Final[dict[str, main_checks.Watch]] = {}   # one for each repository, so that a poll reads only what is new


def main_states(repo: str, landing: int | None = None) -> list[main_checks.Followed]:
    """L1: the state of each landed commit, by `main`'s own runs. `landing`: a pull request that may bring a resolution."""
    try:
        return WATCHES.setdefault(repo, main_checks.Watch(repo)).look(landing)
    except (RuntimeError, main_checks.ResolutionError) as e:
        raise ApiError(f"main's own checks: {e}") from e


def backstop_red(repo: str, landing: int | None = None) -> str | None:
    """K8, L3: the landed commits that `main`'s own run failed on, with no later success and no resolution."""
    return main_checks.red_text(main_states(repo, landing))


def store_published(repo: str, sha: str) -> bool:
    tree: str = gh([f"repos/{repo}/commits/{sha}"])["commit"]["tree"]["sha"]
    out = subprocess.run([sys.executable, str(Path(__file__).with_name("store-artifact.py")), "find", "--repo", repo, "--tree", tree],
                         capture_output=True, text=True, check=False)
    return out.returncode == 0 and "found=true" in out.stdout.splitlines()


MEMO_CHECK: Final = "memo-equal"
MEMO_WORKFLOW: Final = ".github/workflows/audit-full.yml"


def trigger_paths(workflow_text: str) -> tuple[str, ...]:
    """I10 K2: the `paths` of the workflow's `pull_request` trigger, read from the workflow itself, so that the gate
    and the trigger share one list. Only the form the workflow uses is read (block lists under `on:` ->
    `pull_request:` -> `paths:`); anything else raises, so that a reshaped trigger fails the self-test, not silently."""
    lines = workflow_text.splitlines()
    out: list[str] = []
    state = 0   # 0: before `on:`, 1: in `on:`, 2: in `pull_request:`, 3: in its `paths:`
    for line in lines:
        bare = line.split("#", 1)[0].rstrip()
        if not bare:
            continue
        indent = len(bare) - len(bare.lstrip())
        text = bare.strip()
        if state == 0:
            if indent == 0 and text in ("on:", '"on":', "'on':"):
                state = 1
        elif indent == 0:
            break
        elif state == 1 and text == "pull_request:":
            state, base = 2, indent
        elif state == 2 and indent <= base:
            break
        elif state == 2 and text == "paths:":
            state, pbase = 3, indent
        elif state == 3:
            if indent <= pbase:
                break
            m = re.fullmatch(r"-\s*(['\"]?)([^'\"]+)\1", text)
            if m is None:
                raise ValueError(f"{MEMO_WORKFLOW}: unreadable trigger path line {line!r}")
            out.append(m.group(2))
    if not out:
        raise ValueError(f"{MEMO_WORKFLOW}: no pull_request paths found")
    return tuple(out)


def memo_paths() -> tuple[str, ...]:
    """The memo gate's paths: the trigger of the workflow as checked out beside this script (main's, when the
    integrator runs it from main)."""
    return trigger_paths((Path(__file__).resolve().parent.parent / MEMO_WORKFLOW).read_text())


def memo_touched(files: list[str], paths: tuple[str, ...]) -> bool:
    """Whether a refresh's changed files make the memo comparison required again (CM1). GitHub's compare lists at
    most 300 files; a list that long is taken as touching them (the caller passes it truncated)."""
    return len(files) >= 300 or any(fnmatch.fnmatchcase(f, p) for f in files for p in paths)


def advisory_checks(repo: str, number: int, head: str, frozen: str | None = None) -> frozenset[str]:
    """CM1 (doc/CHECKS.md): the memo-equality check must pass once on the frozen head; after clean refreshes
    that bring no change to its trigger paths it is advisory on the head."""
    frozen = frozen_head(repo, number) if frozen is None else frozen
    if frozen == head:
        return frozenset()
    passed = any(c.name == MEMO_CHECK and c.completed and c.conclusion == "success" for c in checks_on(repo, frozen))
    if not passed:
        return frozenset()
    files = gh([f"repos/{repo}/compare/{frozen}...{head}"]).get("files", [])
    if memo_touched([str(f["filename"]) for f in files], memo_paths()):
        return frozenset()
    return frozenset({MEMO_CHECK})


def observe(repo: str, number: int, recorded_main: str, recorded_head: str, moves: int) -> Obs:
    pr = gh([f"repos/{repo}/pulls/{number}"])
    head = pr["head"]["sha"]
    m = main_sha(repo)
    behind = not ancestor(repo, m, head)
    own = in_this_repository(repo, pr)
    if behind and pr.get("mergeable") is False and own:
        git("fetch", "-q", "origin", f"refs/pull/{number}/head", "+refs/heads/main:refs/remotes/origin/main")
    return Obs(pr_open=pr["state"] == "open", main_sha=m, recorded_main=recorded_main, main_moves=moves,
               head_sha=head, recorded_head=recorded_head, behind=behind, mergeable=pr.get("mergeable"),
               store_published=behind and store_published(repo, m),
               main_run_done=main_run_done(repo, m), main_red=backstop_red(repo, number),
               main_change_code=(not behind) or main_change_code(repo, m),
               checks=checks_on(repo, head), docs_only=docs_only(repo, number),
               advisory=advisory_checks(repo, number, head),
               codex_clean=codex_state(repo, number),
               generated_conflict=behind and pr.get("mergeable") is False and own and generated_conflict(m, head))


# I13 Q1 to Q3: the last look before a merge, and the merge request.
# GitHub merges only the head it is told to, but onto whatever `main` is by then. So the look that allows a merge must be
# fresh, and `send_merge` takes nothing but a `FreshLook`, which can't be made from a stale one. The time between the last
# reading of `main` and the merge stays, short: one writer is still the rule.

@dataclass(frozen=True)
class SecondReading:
    head: str
    main: str


def stale(o: Obs, again: SecondReading, paused: main_checks.Paused) -> str | None:
    """Why a look that says "merge" may not be used; None when it may."""
    if paused.times:
        return f"a read had to wait for GitHub ({paused.times} times)"
    if again.head != o.recorded_head:
        return f"the head moved to {again.head[:10]} during the look"
    if again.main != o.recorded_main:
        return f"main moved to {again.main[:10]} during the look"
    return None


@dataclass(frozen=True)
class FreshLook:
    """A look that allows the merge, in which no read had to pause, and the head and `main` read once more after it."""
    obs: Obs
    again: SecondReading
    paused: main_checks.Paused

    def __post_init__(self) -> None:
        if decide(self.obs) != Merge(self.obs.recorded_head) or stale(self.obs, self.again, self.paused) is not None:
            raise ValueError("not a fresh look that allows the merge")


@dataclass(frozen=True)
class ThrownLook:
    why: str
    paused: main_checks.Paused


def second_reading(repo: str, number: int) -> SecondReading:
    """The head, then `main`: the last thing read before the write, since the merge request pins the head only."""
    head: str = gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"]
    return SecondReading(head, main_sha(repo))


def last_look(repo: str, number: int, recorded_main: str, recorded_head: str, moves: int) -> FreshLook | ThrownLook | Action:
    """A whole new look just before the merge (CLAUDE.md: recheck before merge). An `Action`: it no longer says "merge"."""
    before = main_checks.paused()
    o = observe(repo, number, recorded_main, recorded_head, moves)
    a = decide(o)
    if not isinstance(a, Merge):
        return a
    again = second_reading(repo, number)
    paused = main_checks.paused().since(before)
    why = stale(o, again, paused)
    return FreshLook(o, again, paused) if why is None else ThrownLook(why, paused)


@dataclass(frozen=True)
class Merged:
    """The change as GitHub shows it merged."""
    commit: str
    parents: tuple[str, ...]


@dataclass(frozen=True)
class Unanswered:
    """The merge request got no answer, and the change isn't merged as far as GitHub shows."""
    why: str


REFUSED: Final = re.compile(r"HTTP 4\d\d")   # GitHub answered, and didn't merge
MAX_UNANSWERED: Final = 3


def merged_as(repo: str, number: int, sha: str | None = None) -> Merged | None:
    """How the change was merged; None when it isn't. `sha`: the merge commit, when it is known."""
    if sha is None:
        pr = gh([f"repos/{repo}/pulls/{number}"])
        if not pr.get("merged"):
            return None
        sha = str(pr["merge_commit_sha"])
    return Merged(sha, tuple(str(p["sha"]) for p in gh([f"repos/{repo}/commits/{sha}"])["parents"]))


def send_merge(repo: str, number: int, look: FreshLook) -> Merged | Unanswered:
    """The one place that merges. The request is sent once; whatever goes wrong, the pull request then says what became
    of it (Q3). A refusal of GitHub's is an ApiError, as before."""
    try:
        res = gh(["-X", "PUT", f"repos/{repo}/pulls/{number}/merge", "-f", "merge_method=merge", "-f",
                  f"sha={look.obs.recorded_head}"])
    except ApiError as e:
        merged = merged_as(repo, number)
        if merged is None and REFUSED.search(str(e)):
            raise
        return merged or Unanswered(str(e)[:300])
    sha = res.get("sha") if isinstance(res, dict) else None
    return merged_as(repo, number, sha if isinstance(sha, str) else None) or Unanswered("an answer without a commit")


def now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(path: str | None, entry: dict[str, Any]) -> None:
    line = json.dumps({"at": now(), **entry})
    print(line, flush=True)
    if path is not None:
        with open(path, "a", encoding="utf-8") as f:
            f.write(line + "\n")


Outcome = Literal["landed", "would-act", "stopped"]


def integrate(q: Queue, number: int) -> tuple[Outcome, str]:
    """Land one change. Returns ("landed", merge sha), ("would-act", the decision) in a dry run, or
    ("stopped", reason). API errors become a stop with their message (N6: report, never a traceback)."""
    try:
        return _integrate(q, number)
    except (ApiError, KeyError, TypeError, subprocess.CalledProcessError) as e:
        why = f"error: {str(e)[:400]}"
        log(q.logpath, {"pr": number, "event": "stop", "why": why})
        return "stopped", why


def _integrate(q: Queue, number: int) -> tuple[Outcome, str]:
    repo, dry, logpath, poll = q.repo, q.dry, q.logpath, q.poll
    states = main_states(repo, number)
    red = main_checks.red_text(states)
    if red is not None:
        log(logpath, {"pr": number, "event": "stop", "why": red})
        return "stopped", f"incident (K8): {red}"
    waiting = main_checks.pending(states, datetime.now(timezone.utc))
    settled = main_checks.settled_before(states)
    log(logpath, {"event": "main", "settled": None if settled is None else settled.commit[:10],
                  "pending_min": {f.landed.commit[:10]: round(age.total_seconds() / 60) for f, age in waiting}})
    for f, age in waiting:
        if age > main_checks.OVERDUE:
            print(f"integrate: main's own check of {f.landed.commit[:10]} (PR {f.landed.pr}) has no verdict after "
                  f"{age.total_seconds() / 60:.0f} minutes: look at it", file=sys.stderr)
    recorded_main = main_sha(repo)
    recorded_head: str = gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"]
    moves = 0
    log(logpath, {"pr": number, "event": "selected", "main": recorded_main, "head": recorded_head})
    selection = recorded_main
    q.note(number, record.Selected(datetime.now(timezone.utc), recorded_main, recorded_head))
    to_pair = None if dry or not q.pairs else selected_change(repo, number, selection, logpath)   # until its pairs are logged
    main_wait: datetime | None = None   # since when it has waited for `main`'s run
    unanswered = 0                      # merge requests without an answer

    def landed_as(merged: Merged) -> tuple[Outcome, str]:
        # D2 (N1): the head was pinned; the base is checked after the fact: the merge's parents must be the recorded
        # pair, else main moved between the last reading and the merge, and the landed pair went untested.
        log(logpath, {"pr": number, "event": "landed", "merge": merged.commit, "first_parent": merged.parents[0]})
        q.landed(number, merged.commit)
        if to_pair is not None:
            log(logpath, {"pr": number, "event": "pairs", "none": "merged without a wait: no run to share"})
        if merged.parents != (recorded_main, recorded_head):
            return "stopped", (f"incident (N1): landed as {merged.commit[:10]} with the parents "
                               f"{[p[:10] for p in merged.parents]}, not the tested {recorded_main[:10]} and {recorded_head[:10]}")
        return "landed", merged.commit
    while True:
        o = observe(repo, number, recorded_main, recorded_head, moves)
        if unanswered and not o.pr_open:   # a request that got no answer was carried out after all
            late = merged_as(repo, number)
            if late is not None:
                return landed_as(late)
        a = decide(o)
        log(logpath, {"pr": number, "event": a.kind, "decision": str(a), "main": o.main_sha, "head": o.head_sha})
        for_main = isinstance(a, Wait) and a.for_main
        if for_main and main_wait is None:
            main_wait = datetime.now(timezone.utc)
        elif not for_main and main_wait is not None:
            q.note(number, record.MainWait(main_wait, datetime.now(timezone.utc)))
            main_wait = None
        if isinstance(a, Stop):
            return "stopped", a.why
        if dry:
            return "would-act", str(a)
        if isinstance(a, Wait):
            if to_pair is not None:
                log_pairs(repo, selection, to_pair, logpath)
                to_pair = None
            else:
                q.meanwhile(number, o)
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
                    q.note(number, record.Refreshed(datetime.now(timezone.utc), o.main_sha, new, "clean"))
                    break
            else:
                return "stopped", "update-branch did not move the head within five minutes"
            continue
        if isinstance(a, Regenerate):
            branch: str = gh([f"repos/{repo}/pulls/{number}"])["head"]["ref"]
            new = regenerate(o.main_sha, o.head_sha, branch)
            # A plain push: refused when the branch moved since (the refresh descends from the recorded head only).
            git("push", "-q", "origin", f"{new}:refs/heads/{branch}")
            log(logpath, {"pr": number, "event": "regenerated", "head": new, "branch": branch,
                          "review_kept": merge_kind(new, [o.head_sha, o.main_sha], True) in REVIEW_KEPT,
                          "note": "tell the change's thread that its branch moved"})
            for _ in range(60):   # until GitHub shows it on the pull request
                if gh([f"repos/{repo}/pulls/{number}"])["head"]["sha"] != o.head_sha:
                    break
                time.sleep(5)
            recorded_head = new   # any other head is a stop at the next look
            q.note(number, record.Refreshed(datetime.now(timezone.utc), o.main_sha, new, "regenerated"))
            continue
        assert isinstance(a, Merge)
        q.settle(number, a.head)
        look = last_look(repo, number, recorded_main, recorded_head, moves)
        if isinstance(look, ThrownLook):
            log(logpath, {"pr": number, "event": "look-thrown", "why": look.why, "paused_s": round(look.paused.seconds)})
            q.note(number, record.LookThrown(datetime.now(timezone.utc), look.why, round(look.paused.seconds)))
            continue
        if not isinstance(look, FreshLook):
            continue
        merged = send_merge(repo, number, look)
        if isinstance(merged, Unanswered):
            unanswered += 1
            log(logpath, {"pr": number, "event": "merge-unanswered", "why": merged.why})
            q.note(number, record.AnswerLost(datetime.now(timezone.utc), "not merged"))
            if unanswered >= MAX_UNANSWERED:
                return "stopped", f"{unanswered} merge requests got no answer: {merged.why}"
            continue
        return landed_as(merged)


Blocker = int | str     # what holds a change: another change, until it is closed, or a remark, until the queue starts again


def blocker_text(by: Blocker) -> str:
    return f"PR {by}" if isinstance(by, int) else by


@dataclass
class Seen:
    """What the queue knows of an open change at a head."""
    head: str
    comment: int | None
    events: tuple[record.Event, ...]
    saved: tuple[record.Event, ...]            # what the comment holds: behind `events` after a failed write
    segment: tuple[str, ...] = ()              # `frozen_and_after`, once the head's checks were green
    ready: record.Ready | None = None


class Queue:
    """One run of the integrator: what it may land, and the records it keeps of every open change (I11 K1 to K3).
    A record is an aid: an error in keeping one is logged and never holds a landing. Only `choose` acts on one."""

    def __init__(self, repo: str, dry: bool = False, logpath: str | None = None, poll: float = 60.0,
                 ahead: dict[int, str] | None = None, blocked: dict[int, Blocker] | None = None, shadow: bool = False,
                 pairs: bool = False) -> None:
        self.repo, self.dry, self.logpath, self.poll = repo, dry, logpath, poll
        self.ahead, self.blocked, self.shadow, self.pairs = ahead or {}, blocked or {}, shadow, pairs
        self.seen: dict[int, Seen] = {}
        self.shadowed: set[str] = set()        # the front heads a shadow run was considered for
        self.passes: record.Pick | None = None
        self.passed: dict[int, record.Ready | None] = {}   # the readiness, at the selection, of each change passed over
        self.left: list[int] = []              # what this run has yet to land, the front change included
        self.by_age = False

    def write(self, number: int, comment: int | None, events: tuple[record.Event, ...]) -> int | None:
        return comment if self.dry else save_record(self.repo, number, comment, events)

    def save(self, number: int, events: tuple[record.Event, ...]) -> None:
        """Takes the events and writes what the comment lacks. A failed write is logged; the next save, or the next look
        at the change, writes all of it."""
        s = self.seen[number]
        s.events = events
        if s.events != s.saved:
            try:
                s.comment = self.write(number, s.comment, s.events)
                s.saved = s.events
            except OBSERVATION_ERRORS as e:
                log(self.logpath, {"pr": number, "event": "record", "unsaved": str(e)[:300]})

    def load(self, number: int, head: str) -> Seen:
        """Reads the record from GitHub once: this run is its one writer, and a new comment may be listed late."""
        s = self.seen.get(number)
        comment, events, saved = (*load_record(self.repo, number), None) if s is None else (s.comment, s.events, s.saved)
        self.seen[number] = Seen(head, comment, events, events if saved is None else saved)
        return self.seen[number]

    def note(self, number: int, *new: record.Event) -> None:
        """Appends to the change's record."""
        if self.dry:
            return
        try:
            if number not in self.seen:
                self.load(number, "")
            self.save(number, (*self.seen[number].events, *new))
        except OBSERVATION_ERRORS as e:
            log(self.logpath, {"pr": number, "event": "record", "error": str(e)[:300]})

    def look_at(self, number: int, head: str) -> Seen:
        """The change's record, with its `Ready` written when the change has just become ready (K1: once)."""
        s = self.seen.get(number)
        new_head = s is None or s.head != head
        if s is None or new_head:
            s = self.load(number, head)
            if s.events:   # a refresh keeps the readiness recorded before it, whatever its own checks do
                s.segment = tuple(frozen_and_after(self.repo, number))
                s.ready = record.ready_of(s.events, s.segment)
        # At the first sight of a head the whole segment is read: an earlier commit of it may have made the change
        # ready before a refresh whose checks still run. Later only once the head itself is green, to spare the API.
        if s.ready is None and (new_head or required_passed(checks_on(self.repo, head), frozenset({MEMO_CHECK})) is not None):
            s.segment = tuple(frozen_and_after(self.repo, number))
            s.ready = readiness(self.repo, number, list(s.segment), trusted=True)   # `look` skips forks
            if s.ready is not None:
                log(self.logpath, {"pr": number, "event": "ready", "at": record.stamp(s.ready.at), "head": s.ready.head})
                self.save(number, (*s.events, s.ready))
        self.save(number, s.events)   # again, if an earlier write failed
        return s

    def settle(self, number: int, head: str) -> None:
        """Just before the merge: writes the `Ready` of a change that became ready since the last look at it. After the
        merge its history can't be read the same way (every commit of it is then on `main`)."""
        try:
            self.look_at(number, head)
        except OBSERVATION_ERRORS as e:
            log(self.logpath, {"pr": number, "event": "record", "error": str(e)[:300]})

    def blocker(self, number: int, head: str, main: str, open_prs: set[int]) -> str | None:
        """What blocks a ready change: what the integrator said (`--blocked`; another change, until it is closed), or a
        conflict with `main` that its own thread must resolve."""
        said = self.blocked.get(number)
        if said is not None and not (isinstance(said, int) and said not in open_prs):
            return blocker_text(said)
        if ancestor_local(main, head) or not text_merge([head, main]).conflicted or generated_conflict(main, head):
            return None
        return "a conflict with main"

    def plans(self, number: int, open_prs: set[int]) -> None:
        """L10: notes the change that this one was registered to wait for, and when it was closed."""
        events, said = self.seen[number].events, self.blocked.get(number)
        planned = [said] if isinstance(said, int) else []
        closed = {on: closed_at(self.repo, on) for on in {*planned, *record.plans_open(events)} - open_prs}
        noted = record.note_plans(events, planned, closed, datetime.now(timezone.utc))
        if noted != events:
            log(self.logpath, {"pr": number, "event": "planned", "waits_for": record.plans_open(noted)})
            self.save(number, noted)

    def still_ready(self, number: int, head: str) -> bool:
        """The record gives the age only. A change whose review has a finding since, or whose head has a red check,
        is its thread's to mend: it isn't offered, and keeps its age if no edit is needed."""
        red = [c for c in checks_on(self.repo, head) if c.completed and c.conclusion not in ("success", "skipped", "neutral")]
        return codex_state(self.repo, number) is True and not [c for c in red if c.name not in advisory_checks(self.repo, number, head)]

    def look(self) -> list[record.Waiting]:
        """Every open change of this repository into `main` that is not a draft, with its age, as recorded, and what
        blocks it."""
        every = gh_pages(f"repos/{self.repo}/pulls?state=open")
        open_prs = {int(p["number"]) for p in every}   # a draft or a fork's can still be what another waits for
        prs = [p for p in every if p["base"]["ref"] == "main" and not p.get("draft") and in_this_repository(self.repo, p)
               and not is_batch_branch(str(p["head"]["ref"]))]
        if prs:
            git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main",
                *(f"refs/pull/{p['number']}/head" for p in prs))
        main = main_sha(self.repo)
        out: list[record.Waiting] = []
        for p in prs:
            n, head = int(p["number"]), str(p["head"]["sha"])
            try:
                s = self.look_at(n, head)
                self.plans(n, open_prs)
                if s.ready is None:
                    out.append(record.Waiting(n, None))
                    continue
                by = self.blocker(n, head, main, open_prs)
                noted = record.note_block(s.events, by, datetime.now(timezone.utc))
                if noted != s.events:
                    log(self.logpath, {"pr": n, "event": "blocked" if by else "unblocked", "by": by})
                    self.save(n, noted)
                out.append(record.Waiting(n, s.ready.at, len(record.overtakes_of(s.events)), by, is_docs_only(change_files(main, head))))
            except OBSERVATION_ERRORS as e:
                log(self.logpath, {"pr": n, "event": "record", "error": str(e)[:300]})
                out.append(record.Waiting(n, None))
        return out

    def pick(self, waiting: list[record.Waiting], left: list[int]) -> record.Pick | record.Halt | None:
        return record.pick(waiting, left, None if self.by_age or not left else left[0], self.ahead)

    def orders(self, by: int, this: int) -> Orders:
        """What the two orders of these changes would cost (Q5)."""
        git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main")
        return compare_orders(main_sha(self.repo), self.seen[by].head, self.seen[this].head)

    def overtake(self, choice: record.Pick, waiting: list[record.Waiting]) -> record.Halt | None:
        """I13 Q5, Q6: what the oldest of the changes that `choice` goes before would lose is written in its record;
        a Halt when that is more than it has and no reason was given."""
        this = choice.passes[0]
        ready = next(w.ready for w in waiting if w.pr == this)
        assert ready is not None, "only a ready change is overtaken"
        at = datetime.now(timezone.utc)
        left = record.allowance_left(ready, at)
        cost = record.OvertakeCost(at, choice.pr, choice.reason, left, None, None, None, None, None)
        try:
            o = self.orders(choice.pr, this)
            cost = replace(cost, lands_in_min=round(o.by_first.minutes + o.this_second.minutes), by_first=o.by_first.modules,
                           this_second=o.this_second.modules, this_first=o.this_first.modules, by_second=o.by_second.modules)
        except OBSERVATION_ERRORS as e:
            log(self.logpath, {"pr": this, "event": "overtake-cost", "error": str(e)[:300]})
        halt = record.refuse_overtake(this, cost)
        log(self.logpath, {"pr": this, "event": "overtake-cost", **record.encode(cost), "refused": halt is not None})
        if halt is None:
            self.note(this, cost)
        return halt

    def confirmed(self, number: int) -> bool:
        """`still_ready` at the head last looked at. A change that can't be read isn't offered."""
        try:
            return self.still_ready(number, self.seen[number].head)
        except OBSERVATION_ERRORS as e:
            log(self.logpath, {"pr": number, "event": "record", "error": str(e)[:300]})
            return False

    def choose(self) -> record.Pick | record.Halt | None:
        """The next change to land (K3)."""
        waiting, choice = settled_pick(self.look(), lambda waiting: self.pick(waiting, self.left), self.confirmed)
        log(self.logpath, {"event": "order", "ready": [[w.pr, None if w.ready is None else record.stamp(w.ready),
                                                        w.blocked] for w in waiting], "choice": str(choice)})
        if isinstance(choice, record.Pick) and choice.passes:
            choice = self.overtake(choice, waiting) or choice
        self.passes = choice if isinstance(choice, record.Pick) else None
        self.passed = {} if self.passes is None else {n: record.last_ready(self.seen[n].events) for n in self.passes.passes}
        return choice

    def landed(self, number: int, merge: str) -> None:
        """Notes the landing in the change's record, and the overtake in the record of each change it went before. One
        that became ready anew since the selection wasn't passed over as it now stands: that is only logged."""
        at = datetime.now(timezone.utc)
        self.note(number, record.Landed(at, merge))
        if self.passes is not None and self.passes.pr == number:
            for n in self.passes.passes:
                same = record.last_ready(self.seen[n].events) == self.passed[n]
                log(self.logpath, {"pr": n, "event": "overtaken", "by": number, "reason": self.passes.reason,
                                   "counted": same})
                if same:
                    self.note(n, record.Overtaken(at, number, self.passes.reason))

    def after(self, front: int, waiting: list[record.Waiting]) -> int | None:
        """The change that this run would take next if the front one landed now: by its own order, and ready. One that
        waits only for the front change is free then."""
        rest = [replace(w, blocked=None) if w.blocked == f"PR {front}" else w for w in waiting if w.pr != front]
        choice = self.pick(rest, [n for n in self.left if n != front])
        ready = {w.pr for w in rest if w.ready is not None}
        return choice.pr if isinstance(choice, record.Pick) and choice.pr in ready else None

    def meanwhile(self, front: int, o: Obs) -> None:
        """While the front change's checks run: record who else becomes ready and, with `--shadow`, start one trial
        build of the next change on top of the front one (K6). Nothing here can hold or change the landing."""
        if self.dry:
            return
        try:
            waiting = self.look()
            if self.shadow and not o.behind and not o.docs_only and o.head_sha not in self.shadowed and \
                    any(c.name == "build" and c.conclusion == "success" for c in o.checks):
                n = self.after(front, waiting)
                if n is not None and builds_lean(self.repo, n):
                    self.shadowed.add(o.head_sha)
                    e = plan_shadow(self.repo, front, o.head_sha, n, self.seen[n].head, o.main_sha)
                    made = same_build(e, [x for x in self.seen[n].events if isinstance(x, record.Shadow)],
                                      lambda commit: shadow_runs(self.repo, commit))
                    if made is not None:      # its record already names the build: nothing to note
                        log(self.logpath, {"pr": n, "event": "shadow", "reused": str(made)})
                        return
                    push_shadow(e)
                    log(self.logpath, {"pr": n, "event": "shadow", "started": str(e)})
                    self.note(n, e)
        except OBSERVATION_ERRORS as e:
            log(self.logpath, {"pr": front, "event": "meanwhile", "error": str(e)[:300]})


# I13 Q5, Q7: the two orders of two changes, estimated. The minutes of a landing run are a straight line through the
# fifteen landings of 22 December, 09:14 to 17:50 (merge-log.md 3.9 and 3.10; the residual's deviation is 3 minutes),
# against the modules that its change reaches; between two landings the queue took a minute and a half.
RUN_MIN: Final = 9.0
MODULE_MIN: Final = 0.0205
BETWEEN_MIN: Final = 1.5
AGDA_MIN: Final = 7.5   # a run that needs the Agda suite only (CA0): the median of the eight of 24 December (merge-log.md 3.17)


@dataclass(frozen=True)
class Step:
    """One landing in an order: the modules its refresh would build again, and its minutes."""
    modules: int
    minutes: float


@dataclass(frozen=True)
class Orders:
    by_first: Step
    this_second: Step
    this_first: Step
    by_second: Step


def reached(rev: str, files: frozenset[str]) -> frozenset[str]:
    """The modules of `rev` whose build depends on `files`: every one, when the build configuration is among them."""
    if any(excluded_kind(p) == "toolchain" for p in files):
        return frozenset(m for p in git("ls-tree", "-r", "--name-only", rev).splitlines() if (m := module_of(p)) is not None)
    return rebuild_set(rev, files)


def next_step(main: str, head: str) -> tuple[Step, str]:
    """Landing `head` on `main`, and the commit that `main` would then be. What must be built again are the modules that
    both the change and what landed since it was last tested reach: the rest is in the store of one side or the other."""
    if ancestor_local(main, head):
        return Step(0, BETWEEN_MIN), head
    merged = subprocess.run(["git", "merge-tree", "--write-tree", "--name-only", "--no-messages", main, head],
                            capture_output=True, text=True, check=False)   # with .gitattributes: lists are joined
    if merged.returncode != 0:
        raise DoesNotMerge(f"{head[:10]} does not merge cleanly into {main[:10]}")
    new = git("commit-tree", merged.stdout.split()[0], "-p", main, "-p", head, "-m", "An order, estimated: never to be pushed",
              env=CANDIDATE_IDENTITY)
    mine = change_files(main, head)
    if is_docs_only(mine):
        return Step(0, BETWEEN_MIN), new
    if not change_routes.suites(mine).lean:
        return Step(0, BETWEEN_MIN + AGDA_MIN), new
    modules = len(reached(new, mine) & reached(new, change_files(head, main)))
    return Step(modules, BETWEEN_MIN + RUN_MIN + MODULE_MIN * modules), new


def compare_orders(main: str, by: str, this: str) -> Orders:
    by_first, after_by = next_step(main, by)
    this_first, after_this = next_step(main, this)
    return Orders(by_first, next_step(after_by, this)[0], this_first, next_step(after_this, by)[0])


def closed_at(repo: str, number: int) -> datetime:
    return record.parse_time(gh([f"repos/{repo}/pulls/{number}"])["closed_at"])


def ancestor_local(older: str, newer: str) -> bool:
    return subprocess.run(["git", "merge-base", "--is-ancestor", older, newer], capture_output=True, check=False).returncode == 0


def settled_pick(waiting: list[record.Waiting], pick: Callable[[list[record.Waiting]], record.Pick | record.Halt | None],
                 confirmed: Callable[[int], bool]) -> tuple[list[record.Waiting], record.Pick | record.Halt | None]:
    """The choice that `pick` makes once every change that isn't `confirmed` as still ready is taken as not ready, and
    the changes as they were then known. Asking takes seconds for each change, so only those are asked that the choice
    rests on: the one chosen and those it goes before, or for a halt all of them, until none of these is refused. The
    others can't alter it (`record.pick`): each is either younger than the choice, blocked or not of this run."""
    asked: set[int] = set()
    while True:
        choice = pick(waiting)
        if choice is None:
            return waiting, None
        rests_on = {choice.pr, *choice.passes} if isinstance(choice, record.Pick) else {w.pr for w in waiting}
        ask = [w.pr for w in waiting if w.ready is not None and w.pr in rests_on - asked]
        refused = {n for n in ask if not confirmed(n)}
        asked |= set(ask)
        if not refused:
            return waiting, choice
        waiting = [record.Waiting(w.pr, None) if w.pr in refused else w for w in waiting]


def run_queue(q: Queue, prs: list[int], by_age: bool) -> int:
    """Land the listed changes: in the order given, or the oldest ready first (`--ready`)."""
    q.left, q.by_age = list(prs), by_age
    try:
        while q.left:
            try:
                choice = q.choose()
            except (ApiError, KeyError, TypeError) as e:
                choice = record.Halt(f"error: {str(e)[:300]}")
            if choice is None:
                print(f"integrate: none of {q.left} is ready and free of a block", file=sys.stderr)
                return 1
            if isinstance(choice, record.Halt):
                log(q.logpath, {"event": "stop", "why": choice.why})
                print(f"integrate: stopped: {choice.why}", file=sys.stderr)
                return 1
            outcome, detail = integrate(q, choice.pr)
            if outcome == "stopped":
                print(f"integrate: stopped at PR {choice.pr}: {detail}", file=sys.stderr)
                return 1
            if outcome == "would-act":
                print(f"integrate: dry run, PR {choice.pr}: {detail}")
                return 3
            q.left.remove(choice.pr)
        return 0
    finally:
        if q.shadow and not q.dry:
            drop_shadows(q.repo, q.logpath)


# ---------------------------------------------------------------------------------------------------------------
# I11 K6: the next change built early, in shadow. The run is of .github/workflows/shadow.yml, which a push to
# `shadow/**` starts. It publishes a store under a name of its own. The next change's own run restores it when the tree
# it tests is the very tree built early, or differs from it in documentation only (CB3; the rule is `early_refusal` in scripts/store-artifact.py). The queue itself
# never looks at the build's result.

SHADOW_PREFIX: Final = "shadow/"
SHADOW_WORKFLOW: Final = ".github/workflows/shadow.yml"


def newest_ci_run(repo: str, head: str) -> int:
    runs = gh([f"repos/{repo}/actions/runs?head_sha={head}&event=pull_request&per_page=50"])["workflow_runs"]
    ids = [int(r["id"]) for r in runs if r["name"] == "CI"]
    if not ids:
        raise ApiError(f"no CI run on {head[:10]}")
    return max(ids)


def shadow_commit(main: str, front: int, front_head: str, pr: int, head: str, note: str) -> tuple[str, str]:
    """The front head merged into `main`, then the next change's head merged into that: (commit, tree). Nothing
    is checked out or pushed. Raises DoesNotMerge on a conflict."""
    base = main
    tree = ""
    for n, h in ((front, front_head), (pr, head)):
        merged = text_merge([base, h])
        if merged.conflicted:
            raise DoesNotMerge(f"#{n} conflicts in {sorted(merged.conflicted)[:5]}")
        tree = merged.tree
        base = git("commit-tree", tree, "-p", base, "-p", h, "-m",
                   f"Shadow of #{n} (I11 K6): never to be merged\n\n{note}", env=CANDIDATE_IDENTITY)
    return base, tree


def plan_shadow(repo: str, front: int, front_head: str, pr: int, head: str, main: str) -> record.Shadow:
    """The early build that this moment calls for: its commit is made here, and not pushed."""
    note = f"Shadow-front-run: {newest_ci_run(repo, front_head)}\nShadow-next-run: {newest_ci_run(repo, head)}"
    commit, tree = shadow_commit(main, front, front_head, pr, head, note)
    branch = f"{SHADOW_PREFIX}{front}-{pr}-{commit[:8]}"
    return record.Shadow(datetime.now(timezone.utc), front, front_head, head, commit, tree, branch)


def push_shadow(e: record.Shadow) -> None:
    git("push", "-q", "origin", f"{e.commit}:refs/heads/{e.branch}")


@dataclass(frozen=True)
class ShadowRun:
    """What GitHub says of one run of shadow.yml."""
    completed: bool
    conclusion: str | None
    store_kept: bool            # it published a store that hasn't expired (asked of a completed run only)


SHADOW_STARTS: Final = timedelta(minutes=5)   # GitHub may take this long to show the run of a push


def same_build(wanted: record.Shadow, made: list[record.Shadow],
               runs: Callable[[str], list[ShadowRun]]) -> record.Shadow | None:
    """The newest early build already made of the very tree wanted, from the same two heads, which the change's run
    could still use: it is going, or about to, or has a store. After a restart of the queue, the change's record is
    what remembers it. `runs` is asked only about a build that matches."""
    for e in sorted(made, key=lambda e: e.at, reverse=True):
        if (e.tree, e.front_head, e.head) != (wanted.tree, wanted.front_head, wanted.head):
            continue
        of = runs(e.commit)
        if any(not r.completed or (r.conclusion == "success" and r.store_kept) for r in of) or \
                (not of and wanted.at - e.at < SHADOW_STARTS):
            return e
    return None


def shadow_runs(repo: str, commit: str) -> list[ShadowRun]:
    found: list[ShadowRun] = []
    for r in gh([f"repos/{repo}/actions/runs?head_sha={commit}&event=push&per_page=20"])["workflow_runs"]:
        if r["path"] != SHADOW_WORKFLOW:
            continue
        done = r["status"] == "completed"
        kept = done and any(not a["expired"] for a in gh([f"repos/{repo}/actions/runs/{r['id']}/artifacts"])["artifacts"])
        found.append(ShadowRun(done, r["conclusion"], kept))
    return found


def drop_shadows(repo: str, logpath: str | None) -> None:
    """Deletes each shadow branch whose run has ended."""
    try:
        for line in git("ls-remote", "origin", f"refs/heads/{SHADOW_PREFIX}*").splitlines():
            sha, ref = line.split("\t")
            assert ref.startswith(f"refs/heads/{SHADOW_PREFIX}"), ref
            runs = gh([f"repos/{repo}/actions/runs?head_sha={sha}&per_page=20"])["workflow_runs"]
            if runs and all(r["status"] == "completed" for r in runs):
                git("push", "-q", "origin", f":{ref}")
                log(logpath, {"event": "shadow-dropped", "branch": ref})
    except OBSERVATION_ERRORS as e:
        log(logpath, {"event": "shadow-dropped", "error": str(e)[:300]})


def cancel_superseded(repo: str, number: int, dry: bool) -> int:
    """K9: cancels the change's CI runs that are still going on a replaced head to which no review and no required
    check refers."""
    pr = gh([f"repos/{repo}/pulls/{number}"])
    if not in_this_repository(repo, pr):
        print(f"integrate: PR {number} is a fork's", file=sys.stderr)
        return 2
    segment, receipts = frozen_and_after(repo, number), codex_receipts(repo, number)
    _, events = load_record(repo, number)
    for r in gh_pages_of(f"repos/{repo}/actions/runs?branch={pr['head']['ref']}&event=pull_request", "workflow_runs"):
        if r["status"] == "completed" or r["head_sha"] == pr["head"]["sha"]:
            continue
        used = record.head_was_used(r["head_sha"], segment, receipts, events)
        print(f"run {r['id']} ({r['name']}) on {r['head_sha'][:10]}: {'kept, something refers to the head' if used else 'cancelled'}")
        if not used and not dry:
            gh(["-X", "POST", f"repos/{repo}/actions/runs/{r['id']}/cancel"])
    return 0


# ---------------------------------------------------------------------------------------------------------------
# Step I8 (doc/TASK-I8.md): two independent reviewed changes tested once, as one candidate, and landed together.
#
# B2's exclusions are decided from the diff and the import graph, never from a description. The classes:
#   workflow:  .github/** and the code under scripts/ (*.sh, *.py, *.lean): what the gates are and how they run;
#              adding a gate or its test is a workflow change; a plain list under scripts/ (*.txt) is data;
#   toolchain: the build configuration (a change to it rebuilds every module);
#   audit:     a file that decides what the audit checks or accepts (I10 K1, refuse by default): every .lean file
#              under Audit/ and every Cleap/Meta/Audit*.lean, plus three Cleap/Bridge/Audit* modules. What the
#              audit reads (inventory entries, pins) is data: two changes that both edit one file of it
#              overlap and are refused by the overlap rule, so it needs no class of its own;
#   near-root: a change whose rebuild set (scripts/rebuild-sets.py, step I9: the touched modules and every
#              module that imports one) has at least NEAR_ROOT modules, the threshold step I9 reports by.

NEAR_ROOT: Final = 250
WORKFLOW_PREFIX: Final = ".github/"
WORKFLOW_SCRIPT: Final = re.compile(r"^scripts/.*\.(sh|py|lean)$")
TOOLCHAIN_FILES: Final = frozenset({"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json",
                                      "lists/lakefile.lean"})   # step I43: it writes what the audit job imports
AUDIT_ELSEWHERE: Final = frozenset({   # audit policy outside Audit/ and Cleap/Meta/Audit*
    "Cleap/Bridge/AuditAll.lean", "Cleap/Bridge/AuditEqual.lean", "Cleap/Bridge/AuditGates.lean",
})
AUDIT_DATA: Final = frozenset({        # data under the audit's paths (I10 K1), in commits from before step I43
    "Audit/InventoryExamples.lean",
})
AUDIT_CODE_PREFIX: Final = "Cleap/Meta/Audit"   # Cleap/Meta/Audit.lean and the parts split from it (I9)


def is_audit_policy(path: str) -> bool:
    """I10 K1: every `.lean` file under `Audit/` and every `Cleap/Meta/Audit*.lean` is audit policy. The one exception
    was a generated list; the build writes it since step I43, and a study may still ask about a commit that has it."""
    if path in AUDIT_DATA or not path.endswith(".lean"):
        return False
    return path.startswith("Audit/") or path.startswith(AUDIT_CODE_PREFIX) or path in AUDIT_ELSEWHERE


NOT_MODULES: Final = (".lake/", "scripts/", ".git/")


def excluded_kind(path: str) -> str | None:
    """B2's class of one changed path, or None when the path alone excludes nothing."""
    if path.startswith(WORKFLOW_PREFIX) or WORKFLOW_SCRIPT.match(path):
        return "workflow"
    if path in TOOLCHAIN_FILES:
        return "toolchain"
    if is_audit_policy(path):
        return "audit"
    return None


def print_audit_classes() -> None:
    """I10 K1: the class of every tracked file on the audit's paths, printed by the self-test so that a new file,
    and the class it gets, is seen in the log."""
    root = Path(__file__).resolve().parent.parent
    out = subprocess.run(["git", "-C", str(root), "ls-files", "Audit", "Cleap/Meta", "Cleap/Bridge"],
                         capture_output=True, text=True, check=False)
    if out.returncode != 0:
        print("integrate: (no git checkout: audit classes not listed)")
        return
    for f in out.stdout.splitlines():
        name = f.rsplit("/", 1)[-1]
        if f.startswith("Audit/") or name.startswith("Audit"):
            if not f.startswith(("Audit/pins/", "Audit/examples/")):   # one data file for each module
                print(f"integrate: class {excluded_kind(f) or 'data'}: {f}")


def module_of(path: str) -> str | None:
    """The Lean module a path is, as scripts/rebuild-sets.py names it; None for any other file."""
    if not path.endswith(".lean") or path.startswith(NOT_MODULES) or path.rsplit("/", 1)[-1] == "lakefile.lean":
        return None
    return path[:-len(".lean")].replace("/", ".")


@dataclass(frozen=True)
class Change:
    """One reviewed change offered for a candidate. `files`: every path its diff from `main` touches (a rename by
    both paths)."""
    pr: int
    head: str
    title: str
    files: frozenset[str]
    ready: bool                 # its own CI is green on its head and Codex is clean on it (B1)
    docs_only: bool

    @property
    def modules(self) -> frozenset[str]:
        return frozenset(m for m in map(module_of, self.files) if m is not None)


@dataclass(frozen=True)
class Admit:
    kind: Literal["admit"] = "admit"


@dataclass(frozen=True)
class Refuse:
    why: str
    kind: Literal["refuse"] = "refuse"


def admit(a: Change, b: Change, rebuild_a: frozenset[str], rebuild_b: frozenset[str]) -> Admit | Refuse:
    """B1 and B2. `rebuild_x`: the rebuild set of x's modules on the import graph of the candidate (main with both
    changes): the modules Lake rebuilds because x changed. Every reason that applies is reported (T1)."""
    if a.pr == b.pr:
        return Refuse("one change twice")
    why: list[str] = []
    for c in (a, b):
        if not c.ready:
            why.append(f"#{c.pr} is not ready (own CI green and Codex clean on its head)")
        if c.docs_only:
            why.append(f"#{c.pr} is documentation only: its run skips the Lean jobs, so there is no build to share")
        elif not change_routes.suites(c.files).lean:
            why.append(f"#{c.pr} changes Agda only: its run skips the Lean jobs, so there is no build to share")
        kinds = sorted({k for k in map(excluded_kind, c.files) if k is not None})
        if kinds:
            why.append(f"#{c.pr} is {' and '.join(kinds)} code")
    shared = sorted(a.files & b.files)
    if shared:
        why.append(f"the two touch the same files: {', '.join(shared[:3])}" + (" ..." if len(shared) > 3 else ""))
    for c, r in ((a, rebuild_a), (b, rebuild_b)):
        if len(r) >= NEAR_ROOT:
            why.append(f"#{c.pr} is near the root: it rebuilds {len(r)} modules (at least {NEAR_ROOT})")
    # A change depends on the other when it touches a module that imports, directly or not, one the other touches:
    # such a module is in the other's rebuild set.
    for c, other, r in ((b, a, rebuild_a), (a, b, rebuild_b)):
        dep = sorted(c.modules & r)
        if dep:
            why.append(f"#{c.pr} depends on #{other.pr}: {dep[0]} imports a module #{other.pr} changes")
    return Refuse("; ".join(why)) if why else Admit()


@dataclass(frozen=True)
class CObs:
    """One observation of a candidate in flight (I8.2, B3 to B8)."""
    prs_open: tuple[bool, bool]
    main_sha: str
    recorded_main: str
    heads: tuple[str, str]
    recorded_heads: tuple[str, str]
    tip: str | None             # the candidate branch's head on GitHub (None: gone)
    recorded_tip: str
    checks: tuple[Check, ...]   # every check run on the tip
    main_run_failed: bool       # main's newest completed push run is red (B8, K8)
    codex_clean: tuple[bool | None, bool | None]


@dataclass(frozen=True)
class Land:
    tip: str
    kind: Literal["land"] = "land"


@dataclass(frozen=True)
class Discard:
    """B7: the candidate is thrown away; each change is then tested alone against the current main, as usual."""
    why: str
    kind: Literal["discard"] = "discard"


CAction = Wait | Land | Discard | Stop


def decide_candidate(o: CObs) -> CAction:
    """The next step for a candidate. Nothing lands unless main, both heads and the tip are the recorded ones and
    every check on the tip is green (acceptance 1: main never rests on an untested tree)."""
    for n, (is_open, now_, then) in enumerate(zip(o.prs_open, o.heads, o.recorded_heads)):
        if not is_open:
            return Discard(f"change {n + 1} is no longer open")
        if now_ != then:
            return Discard(f"change {n + 1}'s head moved from {then[:10]} to {now_[:10]} during the candidate's run")
    if o.main_run_failed:
        return Stop("incident (B8, K8): main's newest push run is red")
    if o.main_sha != o.recorded_main:
        return Discard(f"main moved from {o.recorded_main[:10]} to {o.main_sha[:10]}: the candidate no longer rests on it")
    if o.tip != o.recorded_tip:
        return Stop(f"the candidate branch moved to {str(o.tip)[:10]}: not the candidate this run built")
    if o.codex_clean != (True, True):
        return Discard("a change's review is no longer clean")
    red = [c.name for c in o.checks if c.completed and c.conclusion not in ("success", "skipped", "neutral")]
    if red:
        return Discard("red check on the candidate: " + ", ".join(sorted(red)))
    required = [c for c in o.checks if c.name == REQUIRED_CHECK]
    if not required:
        return Wait(f"no '{REQUIRED_CHECK}' check on the candidate yet")
    pending = [c.name for c in o.checks if not c.completed]
    if pending:
        return Wait("checks still running on the candidate: " + ", ".join(sorted(pending)))
    if any(c.conclusion != "success" for c in required):
        # The one verdict must have run and passed: a skipped 'all green' says nothing.
        return Discard(f"'{REQUIRED_CHECK}' concluded {required[0].conclusion}, not success")
    return Land(o.recorded_tip)


# The effects of a candidate.

CANDIDATE_IDENTITY: Final = {"GIT_AUTHOR_NAME": "Claude", "GIT_AUTHOR_EMAIL": "noreply@anthropic.com",
                             "GIT_COMMITTER_NAME": "Claude", "GIT_COMMITTER_EMAIL": "noreply@anthropic.com"}


def git(*args: str, env: dict[str, str] | None = None, cwd: str | None = None) -> str:
    out = subprocess.run(["git", *args], capture_output=True, text=True, check=False, cwd=cwd,
                         env=None if env is None else {**os.environ, **env})
    if out.returncode != 0:
        raise ApiError(f"git {' '.join(args)}: {out.stderr.strip()[:300]}")
    return out.stdout.strip()


def rebuild_set(rev: str, files: frozenset[str]) -> frozenset[str]:
    """Step I9's rebuild set of touching `files`, on the import graph of `rev`."""
    # The build writes modules from the entry files (step I43).
    paths = sorted(p for p in files if module_of(p) is not None or p.startswith("Audit/examples/"))
    if not paths:
        return frozenset()
    out = subprocess.run([sys.executable, str(Path(__file__).with_name("rebuild-sets.py")), "--after", rev,
                          "--touch", *paths], capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise ApiError(f"rebuild-sets.py --after {rev[:10]}: {out.stderr.strip()[:300]}")
    lines = out.stdout.splitlines()
    if not lines or not re.match(r"^\d+ of \d+ modules$", lines[0]):
        raise ApiError(f"rebuild-sets.py: unexpected output {lines[:1]}")
    mods = frozenset(l.strip() for l in lines[1:] if l.strip())
    assert len(mods) == int(lines[0].split()[0]), "rebuild-sets.py: count and list disagree"
    return mods


def change_files(base: str, head: str) -> frozenset[str]:
    """Every path the change's diff from its merge base with `base` touches; a rename by both paths."""
    out = git("diff", "--name-status", "-M", f"{base}...{head}")
    paths: set[str] = set()
    for line in out.splitlines():
        parts = line.split("\t")
        paths.update(parts[1:])
    return frozenset(paths)


def is_docs_only(files: frozenset[str]) -> bool:
    return not change_routes.needs_integration(files)


def offered_change(repo: str, number: int, recorded_main: str) -> Change:
    pr = gh([f"repos/{repo}/pulls/{number}"])
    head: str = pr["head"]["sha"]
    git("fetch", "-q", "origin", f"refs/pull/{number}/head")
    o = observe(repo, number, recorded_main, head, 0)
    # Ready alone (B1): the usual decision, with main taken as already merged, would merge it.
    alone = decide(replace(o, behind=False, docs_only=False, main_sha=recorded_main, main_red=None))
    return Change(number, head, str(pr["title"]), change_files(recorded_main, head), alone == Merge(head),
                  o.docs_only)


def pair_verdict(repo: str, main: str, a: Change, b: Change,
                 build: Callable[[str, str, Change, Change, str], str] | None = None,
                 rebuilt: Callable[[str, frozenset[str]], frozenset[str]] = rebuild_set) -> Admit | Refuse:
    """B1 and B2 for two changes, on the import graph of the tree that holds both, as `candidate` decides them: one
    change can add an import of a module that the other touches. (`build`, `rebuilt`: replaced by the self-test.)"""
    try:
        tip = (build or build_candidate)(repo, main, a, b, f"/tmp/pair-{a.pr}-{b.pr}")
    except DoesNotMerge as e:   # no such tree: the reasons that need no graph, and this one
        v = admit(a, b, frozenset(), frozenset())
        return Refuse(f"{v.why}; {e}" if isinstance(v, Refuse) else str(e))
    return admit(a, b, rebuilt(tip, a.files), rebuilt(tip, b.files))


OBSERVATION_ERRORS: Final = (ApiError, KeyError, TypeError, ValueError, AssertionError, OSError,
                             subprocess.CalledProcessError)


def selected_change(repo: str, number: int, main: str, logpath: str | None) -> Change | None:
    """The selected change as it is at its selection, for `log_pairs`; None when it can't be read (logged)."""
    try:
        git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main")
        return offered_change(repo, number, main)
    except OBSERVATION_ERRORS as e:
        log(logpath, {"pr": number, "event": "pairs", "error": str(e)[:300]})
        return None


def log_pairs(repo: str, main: str, a: Change, logpath: str | None) -> None:
    """I10 K10: at each selection, record for every other open change whether it would have been admitted beside the
    selected one `a` on the `main` of the selection, and why not, so that the parked trial can be reopened on evidence.
    Observation only: an error is logged and never holds the landing. Only with `--pairs`, since 24 December: it takes
    about 20 seconds for each other change, which held back the next change's early build by four minutes with a dozen
    waiting, and Tim declined a trial of pairs that day (doc/reports/REPORT-I27.md). It runs at the first wait, when the refresh has started."""
    try:
        open_prs = gh([f"repos/{repo}/pulls?state=open&base=main&per_page=100"])
        others = [int(p["number"]) for p in open_prs if int(p["number"]) != a.pr and not p.get("draft")]
        if not others:
            log(logpath, {"pr": a.pr, "event": "pairs", "others": 0})
        for n in others:
            v = pair_verdict(repo, main, a, offered_change(repo, n, main))
            log(logpath, {"pr": a.pr, "event": "pair", "with": n, "admitted": isinstance(v, Admit),
                          "why": None if isinstance(v, Admit) else v.why})
    except OBSERVATION_ERRORS as e:
        log(logpath, {"pr": a.pr, "event": "pairs", "error": str(e)[:300]})


def build_candidate(repo: str, main: str, a: Change, b: Change, workdir: str) -> str:
    """B3: a commit from the recorded main with each exact head merged in order, by two merge commits that keep
    each change's number and title (B6). Local: nothing is pushed. Deterministic: the merges carry main's commit date and one identity, so
    the same three revisions always make the same tip. Raises DoesNotMerge on a textual conflict."""
    date = git("show", "-s", "--format=%cI", main)
    env = {**CANDIDATE_IDENTITY, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date}
    subprocess.run(["git", "worktree", "remove", "--force", workdir], capture_output=True, check=False)
    git("worktree", "add", "-q", "--detach", workdir, main)
    try:
        for c in (a, b):
            pr = gh([f"repos/{repo}/pulls/{c.pr}"])
            msg = f"Merge pull request #{c.pr} from {pr['head']['label'].replace(':', '/', 1)}\n\n{c.title}"
            r = subprocess.run(["git", "merge", "--no-ff", "-q", "-m", msg, c.head], capture_output=True, text=True,
                               check=False, cwd=workdir, env={**os.environ, **env})
            if r.returncode != 0:
                subprocess.run(["git", "merge", "--abort"], capture_output=True, check=False, cwd=workdir)
                raise DoesNotMerge(f"#{c.pr} does not merge cleanly onto the candidate: {r.stdout.strip()[:200]}")
        tip = git("rev-parse", "HEAD", cwd=workdir)
    finally:
        subprocess.run(["git", "worktree", "remove", "--force", workdir], capture_output=True, check=False)
    first = git("rev-parse", f"{tip}^1")
    assert git("rev-parse", f"{first}^1") == main and git("rev-parse", f"{first}^2") == a.head
    assert git("rev-parse", f"{tip}^2") == b.head
    return tip


def candidate_branch(a: int, b: int) -> str:
    return f"claude/candidate-{a}-{b}"


def candidate_pr(repo: str, branch: str, tip: str, a: Change, b: Change, main: str) -> int:
    """The pull request that runs every gate on the tip (B3), as for any change: GitHub's test merge of the
    tip into main has the tip's tree, and the store published for main's tree is restored (CB2). Not a draft: GitHub
    refuses to merge a draft, and landing (B4) merges this pull request; its title says it is never merged by hand."""
    git("push", "-q", "origin", f"{tip}:refs/heads/{branch}")
    owner = repo.split("/")[0]
    found = gh([f"repos/{repo}/pulls?state=open&head={owner}:{branch}"])
    if found:
        return int(found[0]["number"])
    body = (f"I8 candidate (doc/TASK-I8.md B3): `main` {main[:10]} with #{a.pr} ({a.head[:10]}) and #{b.pr} "
            f"({b.head[:10]}) merged in order. Its gates are the test; it is never reviewed or merged by hand. "
            f"Reviews: #{a.pr}, #{b.pr} (B6). The tree main + #{a.pr} alone is never tested (B5).\n\n"
            "🤖 Generated with [Claude Code](https://claude.com/claude-code)")
    pr = gh(["-X", "POST", f"repos/{repo}/pulls", "-f", f"title=I8 candidate: #{a.pr} + #{b.pr} (landed by the queue script, never by hand)",
             "-f", f"head={branch}", "-f", "base=main", "-f", f"body={body}"])
    return int(pr["number"])


def drop_candidate(repo: str, number: int | None, branch: str) -> None:
    if number is not None:
        gh(["-X", "PATCH", f"repos/{repo}/pulls/{number}", "-f", "state=closed"])
    subprocess.run(["git", "push", "-q", "origin", f":refs/heads/{branch}"], capture_output=True, check=False)


def observe_candidate(repo: str, recorded_main: str, a: Change, b: Change, branch: str, tip: str) -> CObs:
    prs = [gh([f"repos/{repo}/pulls/{c.pr}"]) for c in (a, b)]
    ref = subprocess.run(["gh", "api", f"repos/{repo}/git/ref/heads/{branch}"], capture_output=True, text=True,
                         check=False)
    now_tip = json.loads(ref.stdout)["object"]["sha"] if ref.returncode == 0 else None
    return CObs(prs_open=(prs[0]["state"] == "open", prs[1]["state"] == "open"), main_sha=main_sha(repo),
                recorded_main=recorded_main, heads=(prs[0]["head"]["sha"], prs[1]["head"]["sha"]),
                recorded_heads=(a.head, b.head), tip=now_tip, recorded_tip=tip, checks=checks_on(repo, tip),
                main_run_failed=backstop_red(repo) is not None,
                codex_clean=(codex_state(repo, a.pr), codex_state(repo, b.pr)))


def land_candidate(repo: str, number: int, tip: str, recorded_main: str, a: Change, b: Change) -> str | None:
    """B4: both land or neither, in one merge of the candidate's pull request with its head pinned to the tip (since
    21 December `main` is protected: a change reaches it only through a pull request whose "all green" passed). The
    merge commit has the tip's tree, which is the tree tested, and its first parent must be the recorded main
    (acceptance 1). Returns None when landed and both changes show as merged, else what went wrong."""
    res = gh(["-X", "PUT", f"repos/{repo}/pulls/{number}/merge", "-f", "merge_method=merge", "-f", f"sha={tip}"])
    merged: str = res["sha"]
    commit = gh([f"repos/{repo}/commits/{merged}"])
    first_parent: str = commit["parents"][0]["sha"]
    tip_tree: str = gh([f"repos/{repo}/commits/{tip}"])["commit"]["tree"]["sha"]
    if first_parent != recorded_main or commit["commit"]["tree"]["sha"] != tip_tree:
        return (f"incident (N1): landed as {merged[:10]} on {first_parent[:10]}; the tested pair was main "
                f"{recorded_main[:10]} with the tip {tip[:10]}")
    for _ in range(24):
        if all(gh([f"repos/{repo}/pulls/{c.pr}"])["merged"] for c in (a, b)):
            return None
        time.sleep(5)
    return "landed, but GitHub has not marked both changes merged within two minutes: check them by hand"


def candidate(repo: str, na: int, nb: int, read: str | None, land: bool, logpath: str | None,
              poll: float) -> tuple[str, str]:
    """I8.2. Without `read`: build the candidate locally, check B1/B2 on it, print its combined diff, exit
    ("built", tip): the integrator reads the diff (B3). With `read` = that tip: rebuild it (the same tip, being
    deterministic), run its gates on a pull request of its own, then land it (`land`) or stop at the verdict (a dry
    run, T2). Returns (outcome, detail); outcome is built, would-land, landed, discarded or stopped."""
    try:
        red = backstop_red(repo)
        if red is not None:
            return "stopped", f"incident (K8): {red}"
        git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main")
        recorded_main = main_sha(repo)
        a, b = offered_change(repo, na, recorded_main), offered_change(repo, nb, recorded_main)
        for c in (a, b):
            if not c.ready or c.docs_only:
                return "stopped", str(admit(a, b, frozenset(), frozenset()))
        tip = build_candidate(repo, recorded_main, a, b, f"/tmp/candidate-{na}-{nb}")
        verdict = admit(a, b, rebuild_set(tip, a.files), rebuild_set(tip, b.files))
        log(logpath, {"event": "candidate", "main": recorded_main, "a": [a.pr, a.head], "b": [b.pr, b.head],
                      "tip": tip, "verdict": str(verdict)})
        if isinstance(verdict, Refuse):
            return "stopped", f"refused (B2): {verdict.why}"
        # The combined diff is exactly the two changes: no path that neither change touches.
        combined = frozenset(git("diff", "--name-only", "--no-renames", recorded_main, tip).splitlines())
        names: frozenset[str] = frozenset()
        for c in (a, b):
            names |= frozenset(git("diff", "--name-only", "--no-renames", f"{recorded_main}...{c.head}").splitlines())
        if combined != names:
            return "stopped", f"the candidate's diff differs from the two changes' union: {sorted(combined ^ names)[:5]}"
        if read is None:
            print(git("diff", "--stat", recorded_main, tip))
            print(f"read the whole diff: git diff {recorded_main} {tip}")
            return "built", tip
        if read != tip:
            return "stopped", f"the candidate is now {tip[:10]}, not the {read[:10]} that was read: read it again"
        log(logpath, {"event": "read", "tip": tip, "diff": f"git diff {recorded_main} {tip}"})
        branch = candidate_branch(na, nb)
        number = candidate_pr(repo, branch, tip, a, b, recorded_main)
        # B5, B6: what is tested and what is not, and whose reviews it rests on.
        log(logpath, {"event": "candidate-run", "pr": number, "branch": branch, "tested": tip,
                      "never_tested": git("rev-parse", f"{tip}^1"),
                      "reviews": [f"https://github.com/{repo}/pull/{c.pr}" for c in (a, b)],
                      "run": f"https://github.com/{repo}/pull/{number}/checks"})
        while True:
            act = decide_candidate(observe_candidate(repo, recorded_main, a, b, branch, tip))
            log(logpath, {"event": act.kind, "decision": str(act), "tip": tip})
            if isinstance(act, Wait):
                time.sleep(poll)
                continue
            if isinstance(act, Land):
                if not land:
                    drop_candidate(repo, number, branch)
                    return "would-land", tip
                # Recheck the three revisions and the tip just before the push (B4).
                if decide_candidate(observe_candidate(repo, recorded_main, a, b, branch, tip)) != act:
                    continue
                try:
                    problem = land_candidate(repo, number, tip, recorded_main, a, b)
                finally:
                    drop_candidate(repo, None, branch)
                if problem is not None:
                    return "stopped", problem
                return "landed", tip
            drop_candidate(repo, number, branch)
            return ("discarded" if isinstance(act, Discard) else "stopped"), act.why
    except (ApiError, KeyError, TypeError, subprocess.CalledProcessError) as e:
        return "stopped", f"error: {str(e)[:400]}"


def history(since: str, until: str) -> list[tuple[Change, Change, Admit | Refuse]]:
    """T1: B1/B2 on each pair of consecutive landings of `main` (first parent) in [since, until), each change taken
    as ready (readiness is not replayed: the pairs are an upper bound on what the rule could admit). The rebuild
    sets are taken on the graph of the second landing, which holds both changes."""
    git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main")
    out = git("log", "--first-parent", "--reverse", "--merges", f"--since={since}", f"--until={until}",
              "--format=%H %s", "refs/remotes/origin/main")
    landings: list[tuple[str, Change]] = []
    for line in out.splitlines():
        sha, subject = line.split(" ", 1)
        m = re.match(r"Merge pull request #(\d+)", subject)
        if m is None:
            continue
        first, second = git("rev-parse", f"{sha}^1"), git("rev-parse", f"{sha}^2")
        files = change_files(first, second)
        title = git("show", "-s", "--format=%b", sha).split("\n", 1)[0]
        landings.append((sha, Change(int(m.group(1)), second, title, files, True, is_docs_only(files))))
    rows: list[tuple[Change, Change, Admit | Refuse]] = []
    for (_, a), (rev, b) in zip(landings, landings[1:]):
        rows.append((a, b, admit(a, b, rebuild_set(rev, a.files), rebuild_set(rev, b.files))))
    return rows


# ---------------------------------------------------------------------------------------------------------------
# Self-test (T6 and the waits).

def test_routing(ready: Obs) -> None:
    """CA0: the changes that change_routes.py tests its policy on, read as the queue reads them, from the API's list."""
    real = {n: globals()[n] for n in ("gh", "gh_pages")}
    listed: list[dict[str, Any]] = []
    count = 0
    globals().update(gh=lambda _args: {"changed_files": count}, gh_pages=lambda _path: listed)
    try:
        for name, paths, want in change_routes.FIXTURES:
            if paths is None:
                continue
            listed[:] = [{"filename": p, "status": "modified"} for p in paths]
            count = len(listed)
            assert docs_only("r", 1) == want.none and builds_lean("r", 1) == want.lean, name
            # Behind `main`, every change is refreshed: Agda code and documentation too, though they need no Lean build.
            o = replace(ready, behind=True, store_published=True, docs_only=docs_only("r", 1))
            assert decide(o) == Refresh(), name
            count += 1   # the API kept a file back
            assert not docs_only("r", 1) and builds_lean("r", 1), name
        # A rename counts by both paths.
        for new, old, want in (("agda/x.txt", "Cleap/x.txt", change_routes.EVERYTHING), ("doc/x.md", "scripts/x.py", change_routes.LEAN),
                               ("doc/X.md", "agda/X.lagda.md", change_routes.AGDA), ("doc/a.md", "doc/b.md", change_routes.NONE)):
            listed[:] = [{"filename": new, "previous_filename": old, "status": "renamed"}]
            count = 1
            assert docs_only("r", 1) == want.none and builds_lean("r", 1) == want.lean, (new, old)
        listed[:] = [{"filename": f"doc/{i}.md"} for i in range(3000)]
        count = 3000
        assert not docs_only("r", 1) and builds_lean("r", 1)
    finally:
        globals().update(real)


def self_test() -> int:
    m, h = "m" * 40, "h" * 40
    green = (Check("build", True, "success"), Check(REQUIRED_CHECK, True, "success"))
    ready = Obs(pr_open=True, main_sha=m, recorded_main=m, main_moves=0, head_sha=h, recorded_head=h,
                behind=False, mergeable=True, store_published=False, main_run_done=False, main_red=None,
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
    # I10 K6: a conflict only in generated files is refreshed by the script, when a refresh may start; else it waits.
    gen = replace(behind, mergeable=False, generated_conflict=True)
    assert isinstance(decide(gen), Wait) and decide(replace(gen, store_published=True)) == Regenerate()
    assert decide(replace(gen, docs_only=True)) == Regenerate()     # its short run needs no store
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
    d = decide(replace(behind, main_run_done=True, main_red="main's own check failed on x"))
    assert isinstance(d, Stop) and "K8" in d.why, d
    # The documentation fast path (CD1): behind main, a refresh at once, though no store is there and main's run is going;
    # then it merges once its short run is green and review is clean; no run yet waits; a red run, a finding or a conflict stops.
    late = replace(ready, behind=True, docs_only=True, store_published=False, main_run_done=False)
    assert decide(late) == Refresh() and decide(replace(late, docs_only=False)) != Refresh()
    assert isinstance(decide(replace(late, mergeable=None)), Wait)
    assert isinstance(decide(replace(late, mergeable=False)), Stop)
    doc = replace(ready, docs_only=True)
    assert decide(doc) == Merge(h)
    assert isinstance(decide(replace(doc, checks=())), Wait)
    assert isinstance(decide(replace(doc, checks=(Check(REQUIRED_CHECK, False, None),))), Wait)
    assert isinstance(decide(replace(doc, checks=(Check(REQUIRED_CHECK, True, "failure"),))), Stop)
    assert isinstance(decide(replace(doc, codex_clean=False)), Stop)
    assert isinstance(decide(replace(doc, codex_clean=None)), Wait)
    test_routing(ready)
    # CM1: an advisory memo check after a clean refresh neither holds nor stops the landing.
    memo_run = green + (Check(MEMO_CHECK, False, None),)
    assert isinstance(decide(replace(ready, checks=memo_run)), Wait)
    assert decide(replace(ready, checks=memo_run, advisory=frozenset({MEMO_CHECK}))) == Merge(h)
    # I10 T2 (K2): the gate's paths are the workflow's trigger; a refresh bringing AuditChecks.lean makes it required.
    paths = memo_paths()
    assert "Cleap/Meta/AuditChecks.lean" in paths and "Cleap/Meta/Audit.lean" in paths, paths
    assert memo_touched(["doc/x.md", "Cleap/Meta/AuditChecks.lean"], paths)
    assert not memo_touched(["doc/x.md", "Cleap/Meta/Inventory.lean"], paths)
    assert memo_touched([f"f{i}" for i in range(300)], paths)
    assert trigger_paths("on:\n  pull_request:\n    paths:\n      - 'a/*.lean'\n      - b\njobs:\n") == ("a/*.lean", "b")
    assert memo_touched(["a/x.lean"], ("a/*.lean",))
    try:
        trigger_paths("on:\n  push:\n")
        raise AssertionError("a workflow with no pull_request paths must be refused")
    except ValueError:
        pass
    memo_red = green + (Check(MEMO_CHECK, True, "failure"),)
    assert isinstance(decide(replace(ready, checks=memo_red)), Stop)
    assert decide(replace(ready, checks=memo_red, advisory=frozenset({MEMO_CHECK}))) == Merge(h)
    # Not open; main moved by someone else.
    assert isinstance(decide(replace(ready, pr_open=False)), Stop)
    assert decide(replace(ready, main_sha="q" * 40)) == Retake("q" * 40)
    assert isinstance(decide(replace(ready, main_sha="q" * 40, main_moves=MAX_MAIN_MOVES)), Stop)
    # A required check missing (CI not started on the head): wait, never merge.
    assert isinstance(decide(replace(ready, checks=(Check("build", True, "success"),))), Wait)
    # I11 K2: only the wait for `main`'s run is one. K1: when a head's required checks had passed.
    d = decide(behind)
    assert isinstance(d, Wait) and d.for_main
    d = decide(running)
    assert isinstance(d, Wait) and not d.for_main

    def at(minute: int) -> datetime:
        return datetime(2026, 12, 22, 5, minute, tzinfo=timezone.utc)
    passed = (Check("build", True, "success", at(1)), Check(REQUIRED_CHECK, True, "success", at(9)))
    assert required_passed(passed, frozenset()) == at(9) and required_passed(passed[:1], frozenset()) == at(1)
    assert required_passed((passed[0], Check("scripts", True, "success", at(2))), frozenset()) is None   # no verdict yet
    assert required_passed((), frozenset()) is None
    memo_going = (*passed, Check(MEMO_CHECK, False, None))
    assert required_passed(memo_going, frozenset()) is None and required_passed(memo_going, frozenset({MEMO_CHECK})) == at(9)
    assert required_passed((*passed, Check("audit", True, "failure", at(3))), frozenset()) is None
    self_test_queue()
    self_test_same_build()
    self_test_last_look()
    self_test_regenerate()
    print("integrate: self-test passed (T6: behind main lands; conflict, moved head, red run stop)")
    return self_test_candidate()


def self_test_queue() -> None:
    """I11 T2 on the queue itself, with GitHub replaced: who lands in which order, what is written in whose record,
    and where it stops."""
    def at(minute: int) -> datetime:
        return datetime(2026, 12, 22, 5, minute, tzinfo=timezone.utc)

    class Simulated(Queue):
        def __init__(self, ready: dict[int, datetime | None], **kw: Any) -> None:
            super().__init__("o/r", logpath=os.devnull, **kw)
            self.open = ready
            for n in ready:
                self.seen[n] = Seen(f"h{n}", n, (), ())
            self.down = False
            self.unready: set[int] = set()     # recorded as ready, but with a finding or a red check since
            self.takes: float | None = 0.0     # the minutes of each landing in either order; None: no estimate
            self.written: dict[int, tuple[record.Event, ...]] = {}

        def write(self, number: int, comment: int | None, events: tuple[record.Event, ...]) -> int | None:
            if self.down:
                raise ApiError("GitHub is down")
            self.written[number] = events
            return comment

        def orders(self, by: int, this: int) -> Orders:
            if self.takes is None:
                raise DoesNotMerge("they conflict")
            return Orders(*(Step(n, self.takes) for n in (1, 2, 3, 4)))

        def look(self) -> list[record.Waiting]:
            return [record.Waiting(n, t, len(record.overtakes_of(self.seen[n].events)),
                                   blocker_text(self.blocked[n]) if n in self.blocked else None)
                    for n, t in self.open.items()]

        def still_ready(self, number: int, head: str) -> bool:
            return number not in self.unready

    def land(q: Simulated, prs: list[int], by_age: bool) -> tuple[int, list[int]]:
        order: list[int] = []

        def landing(_: Queue, number: int) -> tuple[Outcome, str]:
            order.append(number)
            del q.open[number]
            q.landed(number, "m")
            return "landed", "m"
        real = globals()["integrate"]
        globals()["integrate"] = landing
        try:
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                return run_queue(q, prs, by_age), order
        finally:
            globals()["integrate"] = real
    three = {7: at(30), 8: at(10), 9: at(20)}
    assert land(Simulated(dict(three)), [7, 8, 9], True) == (0, [8, 9, 7])
    # By hand: 7 overtakes 8 and 9 once, without a reason; 9 would overtake 8 a second time.
    fresh = datetime.now(timezone.utc)
    late = {7: fresh, 8: fresh - timedelta(minutes=20), 9: fresh - timedelta(minutes=10)}
    q = Simulated(dict(late))
    assert land(q, [7, 9, 8], False) == (1, [7])
    assert [type(e) for e in q.seen[8].events] == [record.OvertakeCost, record.Overtaken] and len(record.overtakes_of(q.seen[9].events)) == 1
    # One change ahead, with its reason in the record of the one it passed; the rest by age.
    q = Simulated(dict(three), ahead={9: "7 builds on it"})
    assert land(q, [7, 8, 9], True) == (0, [9, 8, 7])
    e = q.seen[8].events[1]
    assert isinstance(e, record.Overtaken) and (e.by, e.reason) == (9, "7 builds on it")
    # I13 T4: 8 has 25 minutes left. An overtake that would take 26 is refused, and nothing is written; so is one whose
    # cost can't be told; with a reason both go, and the record of the one overtaken says what was expected.
    for takes in (13.0, None):
        q = Simulated(dict(late))
        q.takes = takes
        assert land(q, [7, 8], False) == (1, []) and q.seen[8].events == ()
        q = Simulated(dict(late), ahead={7: "8 builds on it"})
        q.takes = takes
        assert land(q, [7, 8], False) == (0, [7, 8])
        c = q.seen[8].events[0]
        assert isinstance(c, record.OvertakeCost) and (c.by, c.reason, c.left_min) == (7, "8 builds on it", 25), c
        assert (c.lands_in_min, c.this_second) == ((26, 2) if takes else (None, None)), c
    # A change that has a finding since isn't offered, and going before it is no overtake.
    q = Simulated(dict(three))
    q.unready = {8}
    assert land(q, [7, 8, 9], True) == (1, [9, 7]) and q.seen[8].events == ()
    self_test_settled_pick()
    # A change of the build configuration reaches every module (the estimate needs no Lean, only this repository).
    whole = reached("HEAD", frozenset({"lean-toolchain"}))
    assert reached("HEAD", frozenset({"doc/CHECKS.md"})) == frozenset() and "KicsLean.Core" in whole, len(whole)
    core = reached("HEAD", frozenset({"KicsLean/Core.lean"}))
    assert "KicsLean.Core" in core and len(core) < len(whole)
    # A blocked change isn't overtaken; one that isn't ready is left, and the run says so.
    q = Simulated(dict(three), blocked={8: 7})
    assert land(q, [7, 9], True) == (0, [9, 7]) and q.seen[8].events == ()
    assert land(Simulated({7: None, 8: at(10)}), [7, 8], True) == (1, [8])
    q = Simulated(dict(three), blocked={7: 8})
    assert land(q, [7, 8], False) == (1, [])   # by hand too
    # A change that becomes ready between two looks has its `Ready` written before it is merged, and once.
    q = Simulated({7: None})
    when = record.Ready(at(45), at(45), "h7", "h7", "", at(45), at(45), (), "same head")
    names = ("required_passed", "checks_on", "frozen_and_after", "readiness")
    real = {n: globals()[n] for n in names}
    globals().update(required_passed=lambda *_: at(45), checks_on=lambda *_: (), frozen_and_after=lambda *_: ["h7"],
                     readiness=lambda *_, **__: when)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            q.settle(7, "h7")
            q.settle(7, "h7")
            q.landed(7, "m")
    finally:
        globals().update(real)
    assert [type(e) for e in q.written[7]] == [record.Ready, record.Landed]
    # A change that became ready anew after the selection starts a new count.
    q = Simulated(dict(late))
    q.left = [7, 8]
    with contextlib.redirect_stdout(io.StringIO()):
        assert q.choose() == record.Pick(7, (8, 9), None)
        q.note(8, record.Ready(at(45), at(45), "h", "h", "", at(45), at(45), (), "same head"))
        q.landed(7, "m")
    assert not record.overtakes_of(q.seen[8].events) and [type(e) for e in q.seen[9].events] == [record.Overtaken]
    # K6: the shadow takes the change that this run would land next: by age, by hand, or the one ahead; never one that
    # wasn't asked for, isn't ready or is blocked.
    q = Simulated(dict(three))
    q.left, q.by_age = [8, 7], True
    assert q.after(8, q.look()) == 7   # 9 is older and not of this run
    q.left = [8, 7, 9]
    assert q.after(8, q.look()) == 9
    q.by_age = False
    assert q.after(8, q.look()) == 7
    q.by_age, q.ahead = True, {7: "9 builds on it"}
    assert q.after(8, q.look()) == 7
    q.ahead, q.blocked = {}, {9: 5}
    assert q.after(8, q.look()) == 7
    q.blocked = {9: 8}
    assert q.after(8, q.look()) == 9
    q.left, q.by_age = [8], False
    assert q.after(8, q.look()) is None
    # I12 L10: a change is registered to wait for another one: noted before it is ready, and ended when that one closed.
    q = Simulated({7: None}, blocked={7: 310})
    shut = globals()["closed_at"]
    globals()["closed_at"] = lambda _repo, on: at(29)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            for open_prs in ({7, 310}, {7, 310}, {7}, {7}):
                q.plans(7, open_prs)
    finally:
        globals()["closed_at"] = shut
    assert [type(e) for e in q.written[7]] == [record.Planned, record.PlanEnded] and q.written[7][1] == record.PlanEnded(at(29), 310)
    # What `--blocked` says: a change however it is written, else a remark; and only a change's hold ends by itself.
    assert [pr_and_blocker(f"408:{t}") for t in ("409", "PR 409", "pr #409", "#409", " PR409 ")] == [(408, 409)] * 5
    assert pr_and_blocker("408:PR 409 is red") == (408, "PR 409 is red") and pr_and_blocker("8:in CI") == (8, "in CI")
    for wrong in ("408", "408:", "x:409", "408:PR 408"):
        try:
            pr_and_blocker(wrong)
        except argparse.ArgumentTypeError:
            continue
        raise AssertionError(wrong)
    plain = Queue("o/r", logpath=os.devnull, blocked=dict(map(pr_and_blocker, ("408:PR 409", "407:in CI"))))
    assert plain.blocker(408, "h", "m", {408, 409}) == "PR 409" and plain.blocker(407, "h", "m", {407}) == "in CI"
    real_git = {n: globals()[n] for n in ("ancestor_local",)}
    globals().update(ancestor_local=lambda *_: True)
    try:
        assert plain.blocker(408, "h", "m", {408}) is None and plain.blocker(407, "h", "m", {407}) == "in CI"
    finally:
        globals().update(real_git)
    # An event whose write failed is written with the next one, or by the next look at the change.
    q = Simulated(dict(three))
    with contextlib.redirect_stdout(io.StringIO()):
        q.down = True
        q.note(8, record.Landed(at(40), "m"))
        assert q.written == {} and q.seen[8].events == (record.Landed(at(40), "m"),)
        q.down = False
        q.note(8, record.Unblocked(at(41)))
    assert q.written[8] == q.seen[8].events and len(q.written[8]) == 2


def self_test_settled_pick() -> None:
    """Asking only what the choice rests on gives the choice that asking about every change gives: all cases of four
    changes, each younger than the one before it."""
    at = datetime(2026, 12, 22, 5, tzinfo=timezone.utc)
    states = [(True, over, by) for over in (0, 1) for by in (None, "in CI")] + [(False, 0, None)]   # as `look` gives them
    most = 0
    for case in itertools.product(states, repeat=3):
        waiting = [record.Waiting(n, at + timedelta(minutes=n) if ready else None, over, by)
                   for n, (ready, over, by) in enumerate((*case, (True, 0, None)), 1)]
        for bits in range(16):
            still = {n for n in range(1, 5) if bits >> (n - 1) & 1}
            told = [w if w.pr in still else record.Waiting(w.pr, None) for w in waiting]
            for allowed, by_hand, ahead in (((1, 2, 3, 4), None, {}), ((2, 3, 4), None, {}), ((1, 2, 3, 4), None, {3: "why"}),
                                            ((3, 1), 3, {}), ((3, 1), 3, {3: "why"})):
                def pick(w: list[record.Waiting], allowed: tuple[int, ...] = allowed, by_hand: int | None = by_hand,
                         ahead: dict[int, str] = ahead) -> record.Pick | record.Halt | None:
                    return record.pick(w, allowed, by_hand, ahead)
                asked: list[int] = []

                def confirmed(n: int, asked: list[int] = asked, still: set[int] = still) -> bool:
                    asked.append(n)
                    return n in still
                assert settled_pick(waiting, pick, confirmed)[1] == pick(told), (waiting, still, allowed, by_hand, ahead)
                assert len(asked) == len(set(asked)), asked
                most = max(most, len(asked))
    assert most == 4
    # The usual selection asks about one change.
    usual = [record.Waiting(n, at + timedelta(minutes=n)) for n in range(1, 26)]
    once: list[int] = []

    def noting(n: int) -> bool:
        once.append(n)
        return True
    assert settled_pick(usual, lambda w: record.pick(w, range(1, 26), None, {}), noting)[1] == record.Pick(1, (), None)
    assert once == [1]


def self_test_same_build() -> None:
    """An early build of the same tree is taken again after a restart (PR 392 was built twice on 23 December), each
    condition broken in turn; and the queue's own step pushes and notes nothing then."""
    def at(m: int) -> datetime:
        return datetime(2026, 12, 23, 21, m, tzinfo=timezone.utc)
    old = record.Shadow(at(30), 386, "f", "h", "c1", "t", "shadow/386-392-c1")
    want = replace(old, at=at(42), commit="c2", branch="shadow/386-392-c2")
    going, good = ShadowRun(False, None, False), ShadowRun(True, "success", True)
    red, emptied = ShadowRun(True, "failure", False), ShadowRun(True, "success", False)
    asked: list[str] = []

    def one(e: record.Shadow, runs: list[ShadowRun]) -> bool:
        def of(commit: str) -> list[ShadowRun]:
            asked.append(commit)
            return runs
        return same_build(want, [e], of) == e
    assert one(old, [going]) and one(old, [good]) and one(old, [red, good])
    assert not one(old, [red]) and not one(old, [emptied])
    assert not one(old, []) and one(replace(old, at=at(40)), [])      # just pushed: its run doesn't show yet
    asked.clear()
    for other in (replace(old, tree="u"), replace(old, front_head="g"), replace(old, head="i")):
        assert not one(other, [good])
    assert asked == []
    newer = replace(old, at=at(35), commit="c3")
    assert same_build(want, [old, newer], lambda c: [red] if c == "c3" else [good]) == old
    assert same_build(want, [old, newer], lambda _: [good]) == newer and same_build(want, [], lambda _: [good]) is None

    # The queue's step, on a restarted queue whose change has the first build on its record.
    class Restarted(Queue):
        noted: list[record.Event]

        def look(self) -> list[record.Waiting]:
            return []

        def after(self, front: int, waiting: list[record.Waiting]) -> int | None:
            return 392

        def note(self, number: int, *new: record.Event) -> None:
            self.noted.extend(new)
    obs = Obs(True, "m", "m", 0, "f", "f", False, True, True, True, None, True, (Check("build", True, "success"),), False, None)
    for runs, pushed in (([going], []), ([red], [want])):
        q = Restarted("o/r", logpath=os.devnull, shadow=True)
        q.noted, q.seen[392] = [], Seen("h", 1, (old,), ())
        sent: list[record.Shadow] = []
        real = {n: globals()[n] for n in ("builds_lean", "plan_shadow", "push_shadow", "shadow_runs")}
        globals().update(builds_lean=lambda *_: True, plan_shadow=lambda *_: want, push_shadow=sent.append,
                         shadow_runs=lambda *_, r=runs: r)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                q.meanwhile(386, obs)
        finally:
            globals().update(real)
        assert sent == pushed and q.noted == pushed, (runs, sent, q.noted)


class FakeHub:
    """One change on a pretended GitHub, on which `_integrate` runs with its real look and its real merge. `during`: what
    happens while the late reads of a look go on, look by look; `answer`: what becomes of each merge request."""

    def __init__(self, during: list[Callable[[FakeHub], None]], answer: list[Literal["ok", "lost", "lost, merged",
                 "lost, merges late", "refused"]] | None = None) -> None:
        self.main, self.head, self.merged = "m" * 40, "h" * 40, False
        self.during, self.answer = during, answer or []
        self.parents: list[str] = []
        self.requests: list[tuple[str, str]] = []     # (main when it was sent, the pinned head)
        self.late = False

    def merge(self) -> None:
        self.merged, self.parents = True, [self.main, self.head]
        self.main = "z" * 40

    def gh(self, args: list[str]) -> Any:
        path = args[-1] if args[0] != "-X" else args[2]
        if args[0] == "-X":
            assert path.endswith("/merge"), args
            self.requests.append((self.main, args[-1].removeprefix("sha=")))
            what = self.answer.pop(0) if self.answer else "ok"
            if what in ("ok", "lost, merged"):
                self.merge()
            self.late = what == "lost, merges late"
            if what == "refused":
                raise ApiError("gh: Head branch was modified (HTTP 409)")
            if what != "ok":
                raise ApiError("gh: HTTP 502")
            return {"sha": "z" * 40}
        if args[0].endswith("/commits/main"):
            return {"sha": self.main}
        if "/commits/" in args[0]:
            return {"parents": [{"sha": p} for p in self.parents]}
        out = {"head": {"sha": self.head}, "state": "closed" if self.merged else "open", "mergeable": True,
               "merged": self.merged, "merge_commit_sha": "z" * 40}
        if self.late:       # seen as not merged once more, then merged
            self.late = False
            self.merge()
        return out

    def late_read(self, *_: object) -> bool:
        if self.during:
            self.during.pop(0)(self)
        return True


def self_test_last_look() -> None:
    """I13 T1 to T3, T5."""
    m, h, new = "m" * 40, "h" * 40, "n" * 40
    green = (Check("build", True, "success"), Check(REQUIRED_CHECK, True, "success"))

    def quiet(_: FakeHub) -> None: ...

    def pause(_: FakeHub) -> None:
        main_checks.pause(0)

    def move_main(hub: FakeHub) -> None:
        hub.main = new

    def move_head(hub: FakeHub) -> None:
        hub.head = new

    def both(*each: Callable[[FakeHub], None]) -> Callable[[FakeHub], None]:
        def run(hub: FakeHub) -> None:
            for f in each:
                f(hub)
        return run

    def run(hub: FakeHub, **mutant: Any) -> tuple[Outcome, str, list[record.Event]]:
        written: list[record.Event] = []

        class Kept(Queue):
            def note(self, number: int, *es: record.Event) -> None:
                written.extend(es)

            def settle(self, number: int, head: str) -> None: ...

            def meanwhile(self, front: int, o: Obs) -> None: ...
        fakes: dict[str, Any] = {
            "gh": hub.gh, "codex_state": hub.late_read, "main_states": lambda *_: [], "backstop_red": lambda *_: None,
            "ancestor": lambda _r, older, _n: older == m, "in_this_repository": lambda *_: True, "store_published": lambda *_: False,
            "main_run_done": lambda *_: False, "main_change_code": lambda *_: True, "checks_on": lambda *_: green,
            "docs_only": lambda *_: False, "advisory_checks": lambda *_: frozenset(), "selected_change": lambda *_: None, **mutant}
        real = {n: globals()[n] for n in fakes}
        globals().update(fakes)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                # A main that moved leaves the change behind it: the queue would wait and refresh. The test ends there.
                return (*integrate(Kept("o/r", logpath=os.devnull, poll=0), 7), written)
        except StopTest:
            return "stopped", "behind the new main", written
        finally:
            globals().update(real)

    class StopTest(Exception):
        pass

    def behind(*_: object) -> bool:
        raise StopTest

    def lands(hub: FakeHub, **mutant: Any) -> tuple[int, list[record.Event]]:
        """It must land once, on the pair that was tested; the number of requests, and the notes."""
        outcome, why, notes = run(hub, **mutant)
        assert outcome == "landed" and hub.parents == [m, h], (outcome, why)
        return len(hub.requests), notes
    n, notes = lands(FakeHub([]))
    assert n == 1 and [type(e) for e in notes] == [record.Selected, record.Landed], notes
    # T1: `main`, or the head, moves in the last look (the second one), in a read that pauses and in one that doesn't.
    for how in (move_main, move_head):
        for within in (both(pause, how), how):
            hub = FakeHub([quiet, within])
            outcome, why, notes = run(hub, store_published=behind)
            assert outcome == "stopped" and hub.requests == [], (how, why, hub.requests)
            assert [type(e) for e in notes if isinstance(e, record.LookThrown)] == [record.LookThrown], notes
    # T2: reads pause and nothing moved: the look is made again, until one is fresh.
    n, notes = lands(FakeHub([quiet, pause, quiet, both(pause, pause), pause, quiet]))
    assert n == 1 and len([e for e in notes if isinstance(e, record.LookThrown)]) == 2, notes
    # T3: no answer, and merged as recorded; not merged, so from the look again; not merged yet, then merged.
    assert lands(FakeHub([], ["lost, merged"]))[0] == 1
    n, notes = lands(FakeHub([], ["lost", "ok"]))
    assert n == 2 and [type(e) for e in notes if isinstance(e, record.AnswerLost)] == [record.AnswerLost]
    assert lands(FakeHub([], ["lost, merges late"]))[0] == 1, "a request that is carried out late is not sent twice"
    # ... merged with other parents: an incident.
    hub = FakeHub([], ["lost, merged"])
    asked = hub.gh

    def slipped(args: list[str]) -> Any:      # main moves between the second reading and the write
        if args[0] == "-X":
            hub.main = new
        return asked(args)
    outcome, why, _ = run(hub, gh=slipped)
    assert outcome == "stopped" and "incident" in why, why
    # ... never answered: it stops. Refused: it stops at once.
    hub = FakeHub([], ["lost"] * 9)
    assert run(hub)[0] == "stopped" and len(hub.requests) == MAX_UNANSWERED
    hub = FakeHub([], ["refused"])
    assert run(hub)[0] == "stopped" and len(hub.requests) == 1
    # T5: without the second reading, a `main` that moves in a read that doesn't pause is merged onto.
    hub = FakeHub([quiet, move_main])
    run(hub, store_published=behind, second_reading=lambda *_: SecondReading(h, m))
    assert hub.requests == [(new, h)], "the mutant must send the request that T1 forbids"
    # Q2: no fresh look can be made from a stale one, or from one that doesn't say "merge".
    o = Obs(pr_open=True, main_sha=m, recorded_main=m, main_moves=0, head_sha=h, recorded_head=h, behind=False, mergeable=True,
            store_published=False, main_run_done=False, main_red=None, main_change_code=True, checks=green, docs_only=False,
            codex_clean=True)
    same, none = SecondReading(h, m), main_checks.Paused()
    FreshLook(o, same, none)
    for bad in ((o, same, main_checks.Paused(1, 5.0)), (o, SecondReading(h, new), none), (o, SecondReading(new, m), none),
                (replace(o, codex_clean=None), same, none)):
        try:
            FreshLook(*bad)
        except ValueError:
            continue
        raise AssertionError(f"a stale look was accepted: {bad[1:]}")
    print("integrate: last look self-test passed (I13 T1 to T3, T5)")


STAND_IN: Final = """import pathlib, sys
want = "-- generated\\n" + "".join(p.name + "\\n" for p in sorted(pathlib.Path("entries").iterdir()))
if "--list-generated" in sys.argv: print("Gen.lean")
elif "--write" in sys.argv: pathlib.Path("Gen.lean").write_text(want)
"""


def self_test_regenerate() -> None:
    """I10 T7 (K6), on a scratch repository with a stand-in for `lake exe inventory`: a refresh whose only
    differences are regenerated files keeps the review; one hand-edited line in a generated file, or one other file
    changed, asks for a new one. Two changes that each add an entry conflict in the generated file alone (T4)."""
    with tempfile.TemporaryDirectory(prefix="integrate-test-") as d, contextlib.chdir(d):
        tool_file, repo = os.path.join(d, "tool.py"), os.path.join(d, "r")
        Path(tool_file).write_text(STAND_IN)
        tool = Tool((sys.executable, tool_file))
        os.makedirs(os.path.join(repo, "entries"))
        os.chdir(repo)
        env = {**CANDIDATE_IDENTITY, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull}

        def commit(msg: str, files: dict[str, str | None], at: str | None = None) -> str:
            if at is not None:
                git("checkout", "-q", "--detach", at)
            for name, text in files.items():
                if text is None:
                    os.remove(name)
                else:
                    Path(name).write_text(text)
            git("add", "-A")
            git("commit", "-q", "--allow-empty", "-m", msg, env=env)
            return git("rev-parse", "HEAD")

        def added(name: str) -> dict[str, str | None]:
            """An entry added, with the generated file rewritten."""
            names = sorted({p.name for p in Path("entries").iterdir()} | {name})
            return {f"entries/{name}": f"reason of {name}\n", "Gen.lean": "-- generated\n" + "".join(n + "\n" for n in names)}

        def kind(sha: str) -> MergeKind:
            merge = text_merge(git("rev-parse", f"{sha}^1", f"{sha}^2").split())
            return classify_merge(merge, tree_diff(merge.tree, f"{sha}^{{tree}}"), lambda ps: is_regenerated(sha, ps, tool))

        def amended(sha: str, files: dict[str, str | None]) -> str:
            commit("x", files, at=sha)
            return git("commit-tree", git("rev-parse", "HEAD^{tree}"), "-p", f"{sha}^1", "-p", f"{sha}^2", "-m", "m", env=env)

        git("init", "-q", "-b", "base")
        base = commit("base", {".gitattributes": "Gen.lean merge=union\n", "A.lean": "a\n", "B.lean": "b\n", **added("m")})
        head = commit("change", {**added("n"), "A.lean": "a, changed\n"}, at=base)
        main = commit("main", added("o"), at=base)
        assert text_merge([head, main]).conflicted == {"Gen.lean"}, "T4: the entries conflict"
        # The tool's list is asked of a `main` once, whatever number of changes conflict with it; and again after a failure.
        asked: list[str] = []

        class Counting(Tool):
            def generated(self, tree: str) -> frozenset[str]:
                asked.append(git("rev-parse", "HEAD", cwd=tree))
                if len(asked) == 1:
                    raise ApiError("the build failed")
                return super().generated(tree)
        counting = Counting(tool.command)
        try:
            generated_conflict(main, head, counting)
            raise AssertionError("a failure to list the files must not count as an answer")
        except ApiError:
            pass
        third = commit("change 2", added("p"), at=base)
        both = commit("change 3", {**added("q"), "A.lean": "a, by q\n"}, at=base)
        later = commit("main 1b", {**added("r"), "A.lean": "a, on main\n"}, at=main)
        assert generated_conflict(main, head, counting) and generated_conflict(main, third, counting) and asked == [main, main]
        assert generated_conflict(later, third, counting) and not generated_conflict(later, both, counting), "another file conflicts too"
        assert asked == [main, main, later], "each main has its own list"
        # PR 532: two common ancestors. git's merge is clean, so the script makes it, without asking the tool for its list first.
        early, part = commit("main 0", {"B.lean": "b, on main\n"}, at=base), commit("part", {"A.lean": "a, part\n"}, at=base)
        def joined(first: str, second: str) -> str:
            return git("commit-tree", text_merge([first, second]).tree, "-p", first, "-p", second, "-m", "join", env=env)
        ahead = commit("on top", {"C.lean": "c\n"}, at=joined(early, part))
        landed = joined(commit("main 1", {"D.lean": "d\n"}, at=early), part)
        assert len(git("merge-base", "--all", ahead, landed).split()) == 2 and generated_conflict(landed, ahead, counting)
        assert kind(regenerate(landed, ahead, "x", tool)) == "clean" and asked == [main, main, later]
        good = regenerate(main, head, "x", tool)
        assert git("show", f"{good}:Gen.lean") == "-- generated\nm\nn\no" and kind(good) == "regenerated", kind(good)
        assert kind(amended(good, {"Gen.lean": "-- generated\nm\nn\no\n-- by hand\n"})) == "conflict"
        assert kind(amended(good, {"B.lean": "b, changed\n"})) == "conflict"
        assert kind(amended(good, {"notes.txt": "new\n"})) == "conflict"
        # A merge clean for git and equal to it; the same with an edit.
        other = commit("main 2", {"B.lean": "b, changed\n"}, at=base)
        git("checkout", "-q", "--detach", head)
        git("merge", "-q", "--no-ff", "-m", "m", other, env=env)
        clean = git("rev-parse", "HEAD")
        assert kind(clean) == "clean" and kind(amended(clean, {"A.lean": "a, edited\n"})) == "edited"
        # A file changed on one side and deleted on the other: a conflict, although the merge kept git's version.
        gone = commit("main 3", {**added("o"), "A.lean": None}, at=base)
        kept = git("commit-tree", f"{good}^{{tree}}", "-p", head, "-p", gone, "-m", "m", env=env)
        assert text_merge([head, gone]).conflicted == {"Gen.lean", "A.lean"} and kind(kept) == "conflict"
        try:
            regenerate(gone, head, "x", tool)
            raise AssertionError("a conflict outside the generated files must be refused")
        except ApiError as e:
            assert "A.lean" in str(e), e
        os.chdir(d)
    print("integrate: regenerated refresh self-test passed (I10 T7)")


def self_test_candidate() -> int:
    """I8: B1/B2 (admit) and the candidate's decisions: T3 (a red candidate is discarded, nothing lands), T4 (a
    head that moves during the run: nothing lands)."""
    a = Change(1, "a" * 40, "one", frozenset({"Cleap/X.lean", "Audit/pins/generated/Cleap.X.pin"}), True, False)
    b = Change(2, "b" * 40, "two", frozenset({"Cleap/Y.lean", "doc/trace/Y.md"}), True, False)
    small_a, small_b = frozenset({"Cleap.X", "Cleap.Z"}), frozenset({"Cleap.Y"})
    assert admit(a, b, small_a, small_b) == Admit()
    def refused(x: Admit | Refuse, word: str) -> bool:
        return isinstance(x, Refuse) and word in x.why
    assert refused(admit(a, a, small_a, small_a), "twice")
    assert refused(admit(replace(a, ready=False), b, small_a, small_b), "not ready")
    assert refused(admit(a, replace(b, docs_only=True), small_a, small_b), "documentation")
    assert refused(admit(a, replace(b, files=frozenset({"agda/src/X.agda", "doc/trace/Y.md"})), small_a, small_b), "Agda only")
    for path, kind in ((".github/workflows/ci.yml", "workflow"), ("scripts/test-checks.sh", "workflow"),
                       ("scripts/check-classical.sh", "workflow"), ("scripts/store-artifact.py", "workflow"),
                       ("Audit/ExceptionData.lean", "audit"),
                       ("lakefile.toml", "toolchain"), ("lists/lakefile.lean", "toolchain"), ("lean-toolchain", "toolchain"),
                       ("Cleap/Meta/Audit.lean", "audit"), ("Cleap/Meta/AuditChecks.lean", "audit"),
                       ("Audit/Coverage.lean", "audit")):
        assert excluded_kind(path) == kind, path
        assert refused(admit(a, replace(b, files=b.files | {path}), small_a, small_b), kind), path
    for path in ("scripts/migrated.txt", "Audit/examples/Cleap.Y.entry", "Audit/pins/types/Cleap.Y.pin", "doc/CHECKS.md", "Cleap/Meta/Inventory.lean"):
        assert excluded_kind(path) is None, path
    # Overlap: a shared data file (a pin) refuses, though each change alone may touch it.
    shared = "Audit/pins/types/Cleap.Y.pin"
    assert refused(admit(replace(a, files=a.files | {shared}), replace(b, files=b.files | {shared}), small_a, small_b),
                   "same files")
    # Near the root, either side.
    big = frozenset(f"M{i}" for i in range(NEAR_ROOT))
    assert refused(admit(a, b, big, small_b), "#1 is near the root")
    assert refused(admit(a, b, small_a, big | {"Cleap.Y"}), "#2 is near the root")
    assert admit(a, b, frozenset(list(big)[:NEAR_ROOT - 1]), small_b) == Admit()
    # Dependence: b touches a module that imports one a touches (it is in a's rebuild set), or the other way.
    assert refused(admit(a, b, small_a | {"Cleap.Y"}, small_b), "#2 depends on #1")
    assert refused(admit(a, b, small_a, small_b | {"Cleap.X"}), "#1 depends on #2")
    # I10 T1 (K1): policy by default.
    for path in ("Audit/Library.lean", "Audit/Inventory.lean", "Audit/New.lean", "Cleap/Meta/AuditNew.lean"):
        assert excluded_kind(path) == "audit", path
    for path in ("Audit/pins/generated/Cleap.X.pin", "Audit/README.md"):
        assert excluded_kind(path) is None, path
    print_audit_classes()
    assert module_of("scripts/audit-full.lean") is None and module_of("Cleap/Y.lean") == "Cleap.Y"
    assert module_of("doc/trace/Y.md") is None
    # The candidate's decisions.
    m, t = "m" * 40, "t" * 40
    green = (Check("build", True, "success"), Check(REQUIRED_CHECK, True, "success"))
    ok = CObs(prs_open=(True, True), main_sha=m, recorded_main=m, heads=(a.head, b.head), recorded_heads=(a.head, b.head),
              tip=t, recorded_tip=t, checks=green, main_run_failed=False, codex_clean=(True, True))
    assert decide_candidate(ok) == Land(t)
    assert isinstance(decide_candidate(replace(ok, checks=())), Wait)
    # Every reason is reported, not only the first.
    both = admit(replace(a, docs_only=True), replace(b, files=b.files | {"lakefile.toml"}), small_a, small_b)
    assert refused(both, "documentation") and refused(both, "toolchain"), both
    # The one verdict must pass: a skipped 'all green' discards; a review gone bad discards before any wait.
    d = decide_candidate(replace(ok, checks=(Check("build", True, "success"), Check(REQUIRED_CHECK, True, "skipped"))))
    assert isinstance(d, Discard) and "not success" in d.why, d
    assert isinstance(decide_candidate(replace(ok, checks=(), codex_clean=(True, False))), Discard)
    assert isinstance(decide_candidate(replace(ok, checks=(Check("build", True, "success"),
                                                           Check(REQUIRED_CHECK, False, None)))), Wait)
    # T3: a red candidate is discarded (B7), even while other checks still run.
    d = decide_candidate(replace(ok, checks=(Check("build", True, "failure"), Check(REQUIRED_CHECK, False, None))))
    assert isinstance(d, Discard) and "red check" in d.why, d
    # T4: a head that moves during the run: discarded, nothing lands, even when the tip is green.
    for heads in ((a.head, "z" * 40), ("z" * 40, b.head)):
        d = decide_candidate(replace(ok, heads=heads))
        assert isinstance(d, Discard) and "head moved" in d.why, d
    assert isinstance(decide_candidate(replace(ok, prs_open=(True, False))), Discard)
    d = decide_candidate(replace(ok, main_sha="q" * 40))
    assert isinstance(d, Discard) and "main moved" in d.why, d
    assert isinstance(decide_candidate(replace(ok, tip="u" * 40)), Stop)
    assert isinstance(decide_candidate(replace(ok, tip=None)), Stop)
    assert isinstance(decide_candidate(replace(ok, main_run_failed=True)), Stop)
    for codex in ((True, None), (False, True)):
        assert isinstance(decide_candidate(replace(ok, codex_clean=codex)), Discard)
    # Codex's summary state (the newer form): completed and clean, a finding, still running, malformed.
    st = ('<!-- codex-review-state:v1 &#123;"code_review":&#123;"commit_sha":"%s","has_any_findings":%s,'
          '"has_unresolved_findings":%s,"status":"%s"&#125;&#125; -->')
    assert codex_summary(st % ("a" * 40, "false", "false", "completed")) == ("a" * 40, True)
    assert codex_summary((st % ("a" * 40, "false", "false", "completed")).replace("&#123;", "{").replace("&#125;", "}")) \
        == ("a" * 40, True)
    for unresolved in ("true", "null"):
        assert codex_summary(st % ("a" * 40, "true", unresolved, "completed")) == ("a" * 40, False)
    assert codex_summary(st % ("a" * 40, "true", "false", "completed")) is None   # no verdict: the receipts decide
    assert codex_summary(st % ("a" * 40, "null", "null", "running")) is None
    assert codex_summary("<!-- codex-review-state:v1 {not json} -->") is None
    # I10 K10: a logged pair is judged on the tree that holds both changes, where one may import what the other
    # touches though neither does on main; two changes that conflict are refused for that.
    pa = Change(1, "1" * 40, "", frozenset({"Cleap/Bridge/X.lean"}), True, False)
    pb = Change(2, "2" * 40, "", frozenset({"Cleap/Bridge/Y.lean"}), True, False)
    x, y = "Cleap.Bridge.X", "Cleap.Bridge.Y"
    graphs = {("main", pa.files): {x}, ("tip", pa.files): {x, y}, ("main", pb.files): {y}, ("tip", pb.files): {y}}

    def graph(rev: str, files: frozenset[str]) -> frozenset[str]:
        return frozenset(graphs[rev, files])

    def conflict(*_: object) -> str:
        raise DoesNotMerge("#2 does not merge cleanly onto the candidate")
    assert isinstance(admit(pa, pb, graph("main", pa.files), graph("main", pb.files)), Admit)
    pv = pair_verdict("r", "main", pa, pb, lambda *_: "tip", graph)
    assert isinstance(pv, Refuse) and "imports a module #1 changes" in pv.why, pv
    pv = pair_verdict("r", "main", pa, pb, conflict, graph)
    assert isinstance(pv, Refuse) and "does not merge" in pv.why, pv
    # I10 T8 (K10): `candidate --land` refuses before any call to GitHub or git (so it changes nothing).
    err = io.StringIO()
    with contextlib.redirect_stderr(err):
        assert main_candidate(["--read", t, "--land", "1", "2"]) == 2
        assert main_candidate(["--land", "1", "2"]) == 2
    assert "parked" in err.getvalue(), err.getvalue()
    print("integrate: candidate self-test passed (B1/B2 refusals; T3 red discarded, T4 moved head discarded; T8 --land refused)")
    return 0


LAND_REFUSED: Final = ("candidate --land refused: the trial of two changes is parked (Tim, 21 December; "
                       "doc/integration/PLAN.md section 7, doc/TASK-I10.md K10). The dry run (--read) still works.")


CANDIDATE_EXIT: Final = {"landed": 0, "stopped": 1, "would-land": 3, "built": 4, "discarded": 5}


def main_candidate(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(prog="integrate.py candidate")
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--read", default=None, metavar="TIP", help="the tip whose combined diff was read: run it")
    ap.add_argument("--land", action="store_true", help="refused: the trial is parked (I10 K10)")
    ap.add_argument("--log", default=None)
    ap.add_argument("--poll", type=float, default=60.0)
    ap.add_argument("prs", nargs=2, type=int)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    if args.land:
        print(f"integrate: {LAND_REFUSED}", file=sys.stderr)
        return 2
    outcome, detail = candidate(args.repo, args.prs[0], args.prs[1], args.read, args.land, args.log, args.poll)
    print(f"integrate: candidate #{args.prs[0]} + #{args.prs[1]}: {outcome}: {detail}")
    return CANDIDATE_EXIT[outcome]


def main_history(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(prog="integrate.py candidate-history")
    ap.add_argument("--since", required=True)
    ap.add_argument("--until", required=True)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    try:
        rows = history(args.since, args.until)
    except ApiError as e:
        print(f"integrate: {e}", file=sys.stderr)
        return 1
    for a, b, v in rows:
        print(f"#{a.pr} + #{b.pr}: " + ("admitted" if isinstance(v, Admit) else f"refused: {v.why}"))
    print(f"{sum(isinstance(v, Admit) for _, _, v in rows)} of {len(rows)} consecutive pairs admitted")
    return 0


def pr_and_text(s: str) -> tuple[int, str]:
    pr, _, text = s.partition(":")
    if not pr.isdigit() or not text.strip():
        raise argparse.ArgumentTypeError(f"not PR:TEXT: {s!r}")
    return int(pr), text.strip()


def pr_and_blocker(s: str) -> tuple[int, Blocker]:
    """`PR:BY`. A text that is nothing but another change's number, however it is written, is that change: read as a
    remark, it would hold this one for good (PR 408 was held after 409 had landed, 24 December)."""
    pr, text = pr_and_text(s)
    m = re.fullmatch(r"(?:PR\s*)?#?(\d+)", text, re.IGNORECASE)
    if m is None:
        return pr, text
    if int(m.group(1)) == pr:
        raise argparse.ArgumentTypeError(f"a change can't wait for itself: {s!r}")
    return pr, int(m.group(1))


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    if argv[:1] == ["candidate"]:
        return main_candidate(argv[1:])
    if argv[:1] == ["candidate-history"]:
        return main_history(argv[1:])
    if argv[:1] == ["cancel-superseded"]:
        rest = [a for a in argv[1:] if a != "--dry-run"]
        if len(rest) != 1 or not rest[0].isdigit():
            print("usage: integrate.py cancel-superseded [--dry-run] PR", file=sys.stderr)
            return 2
        return cancel_superseded("trbarbour/cleap", int(rest[0]), "--dry-run" in argv)
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--log", default=None)
    ap.add_argument("--poll", type=float, default=60.0)
    ap.add_argument("--ready", action="store_true", help="land the oldest ready change of the list first (I11 K3)")
    ap.add_argument("--ahead", action="append", default=[], type=pr_and_text, metavar="PR:REASON",
                    help="a change that others depend on may go before one older change, once")
    ap.add_argument("--blocked", action="append", default=[], type=pr_and_blocker, metavar="PR:BY",
                    help="a change that can't land yet: BY is another change's number (until it is closed) or a text")
    ap.add_argument("--shadow", action="store_true", help="build the next change early, in shadow (I11 K6)")
    ap.add_argument("--pairs", action="store_true", help="log which open changes could have shared the front's run (I10 K10)")
    ap.add_argument("prs", nargs="+", type=int)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    if len(set(args.prs)) != len(args.prs):
        print("integrate: a change is listed twice", file=sys.stderr)
        return 2
    return run_queue(Queue(args.repo, args.dry_run, args.log, args.poll, dict(args.ahead), dict(args.blocked),
                           args.shadow, args.pairs), args.prs, args.ready)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
