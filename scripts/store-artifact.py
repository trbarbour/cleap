#!/usr/bin/env python3
"""Find the Lake store published for a tree, and decide whether a run may restore it (step I7.3,
doc/TASK-I7.md K5, K6, K7; doc/CHECKS.md CB2).

A green build job uploads its pruned Lake store as one artifact named by the hash of the tree it built,
`lakestore-v4-Linux-X64-tree-<tree>.tar.zst` (K5). A later run asks for the artifact of a tree (a pull request run:
its base's tree; `main`'s run: its own tree) and restores it only when the producing run
  - is a run of ci.yml, in this repository, on a head in this repository (the repository is public: a run on a fork's
    pull request runs here too, with the fork's workflow file, and could upload any name),
  - concluded success (every job green, so the build that wrote the store passed `--wfail`),
  - and tested a head that is now an ancestor of `main` (it landed, or it is `main`).
Refusals and API errors are not failures: the run then falls back to `main`'s cache, as before (K7),
and says so.

**Early builds** (step I11 K8; Tim, 22 December). While the front change of the queue is checked, shadow.yml builds the
next change on top of it. The next change's own run may restore that build's store, by a rule of its own
(`early_refusal`), for the commit that was built has not landed and never will. All of it is read from GitHub's record of
the run and its commit, none from the store's name:
  - the run is a push run of shadow.yml, in this repository, on a commit of this repository, and concluded success;
  - the commit's tree is the very tree under test, so its sources, its workflow and its scripts are the reviewed ones; or
    it differs from it in documentation only (Tim, 24 December), by the whole difference of the two trees and the one
    policy of paths (`refusal` in scripts/early_docs.py). Then everything but the documents is the reviewed one;
  - the commit merges a front change that has landed, and the change under test (`Lineage`), so the stores that the
    build started from came from runs of reviewed code: shadow.yml holds each to its commit (`check-input`).
`main`'s runs never read one, nor any store of a pull request: they compile again, from `main`'s own caches.

Usage:
    scripts/store-artifact.py find --repo OWNER/NAME (--tree TREE | --base COMMIT) [--prefix PREFIX] [--main main]
    scripts/store-artifact.py name --tree TREE
    scripts/store-artifact.py shadow-name --tree TREE      (I11 K6: an early build's store)
    scripts/store-artifact.py find-early --repo OWNER/NAME --tree TREE --head SHA --pr N [--main main] [--wait SECONDS]
    scripts/store-artifact.py check-input --repo OWNER/NAME --run ID --head SHA
    scripts/store-artifact.py --self-test

`find --base` looks for the store of the commit's tree, then of its first parents' in turn as long as the landings between
changed nothing that the Lean build reads (scripts/change_routes.py): a landing of documents or of the Agda study builds no
Lean and publishes no store. It runs in a checkout that holds these commits; where the history ends, so does the search.

`find` prints `found=true|false`, `run=<id>`, `name=<artifact name>` and `reason=<text>` lines, ready
for `$GITHUB_OUTPUT`, and exits 0; it exits 2 on bad arguments. `find-early` prints the same, and `artifact=<id>`; an
admissible early build that is still running is waited for, at most SECONDS, after a line `waiting=<run>` (its caller,
scripts/early_build.py, has the ordinary build running meanwhile). It runs in the checkout that is tested, GitHub's
merge of the pull request into its base. `check-input` exits 1,
saying why, unless the run is a pull request's run of ci.yml on that head, in this repository, whose build job passed. Needs `gh` (GH_TOKEN in Actions).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Final

import change_routes   # which checks a landing needs, by its paths
import early_docs   # whether two trees differ in documentation only

GOOD_EVENTS: Final = ("pull_request", "push")
WORKFLOW: Final = ".github/workflows/ci.yml"
# The store's namespace, as in ci.yml's cache keys (CB1). The tree hash already fixes the toolchain (the file
# lean-toolchain is in the tree); the runner's OS and architecture are part of the name, as in the cache keys.
PREFIX: Final = "lakestore-v4-Linux-X64"
# I11 K6: the shadow runs' workflow and the name of their store. `refusal` never admits one, whatever its name; only
# `early_refusal` does, for a pull request's run.
SHADOW_WORKFLOW: Final = ".github/workflows/shadow.yml"
SHADOW_PREFIX: Final = "shadowstore-v4-Linux-X64"
ME: Final = ("-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false")     # the self-test's commits


def artifact_name(tree: str, prefix: str = PREFIX) -> str:
    return f"{prefix}-tree-{tree}.tar.zst"


def shadow_name(tree: str) -> str:
    return f"{SHADOW_PREFIX}-tree-{tree}.tar.zst"


@dataclass(frozen=True)
class Candidate:
    """One artifact with the requested name, and what the API says about its producing run."""
    artifact_id: int
    name: str
    expired: bool
    created_at: str
    run_id: int
    run_repo: str            # the repository the run belongs to
    head_repo: str | None    # the repository of the run's head commit (a fork for a fork's PR)
    event: str
    conclusion: str | None
    head_sha: str
    workflow: str            # the producing run's workflow file


def refusal(c: Candidate, repo: str, landed: Callable[[str], bool]) -> str | None:
    """None when the run may restore the artifact; else why not (K6). `landed(sha)` says whether
    `sha` is an ancestor of `main` (or is `main`); it is asked last, being the one API call."""
    if c.expired:
        return "expired"
    if c.run_repo != repo:
        return f"produced by a run of {c.run_repo}"
    if c.head_repo != repo:
        return f"produced by a run on a head in {c.head_repo}"
    if c.workflow != WORKFLOW:
        return f"produced by the workflow {c.workflow}"
    if c.event not in GOOD_EVENTS:
        return f"produced by a {c.event} run"
    if c.conclusion != "success":
        return f"its run concluded {c.conclusion}"
    if not landed(c.head_sha):
        return f"its head {c.head_sha[:10]} has not landed"
    return None


def choose(cands: list[Candidate], repo: str, landed: Callable[[str], bool]) -> tuple[Candidate | None, list[str]]:
    """The newest admissible candidate, and a reason for each refused one (newest first)."""
    reasons: list[str] = []
    for c in sorted(cands, key=lambda c: c.created_at, reverse=True):
        why = refusal(c, repo, landed)
        if why is None:
            return c, reasons
        reasons.append(f"run {c.run_id}: {why}")
    return None, reasons


@dataclass(frozen=True)
class EarlyRun:
    """What the API says about a run of shadow.yml."""
    run_id: int
    run_repo: str
    head_repo: str | None
    event: str
    workflow: str
    status: str              # "completed", or not yet
    conclusion: str | None
    head_sha: str
    tree: str                # the tree of the head commit, by GitHub's record of the commit
    branch: str              # its name says which change it was built for: a hint, which only leaves runs out


@dataclass(frozen=True)
class Lineage:
    """The two changes that an early build's commit merges: the front one, then the next one."""
    front: str
    next: str


def early_refusal(r: EarlyRun, repo: str, tree: str, lineage: Callable[[str], Lineage | None],
                  landed: Callable[[str], bool], in_change: Callable[[str], bool],
                  differs: Callable[[EarlyRun], str | None]) -> str | None:
    """None when a run that tests `tree` may restore this early build's store, or may wait for it if it is still going;
    else why not. `in_change(sha)`: is `sha` the head under test or an ancestor of it? `differs(r)`: why the tree that `r`
    built can't stand for `tree`, None if they differ in documentation only; asked of another tree alone. The run's own
    record is judged first, then the API is asked, and the commit is fetched last."""
    if r.run_repo != repo:
        return f"a run of {r.run_repo}"
    if r.head_repo != repo:
        return f"a run on a commit in {r.head_repo}"
    if r.workflow != SHADOW_WORKFLOW:
        return f"a run of the workflow {r.workflow}"
    if r.event != "push":
        return f"a {r.event} run"
    if r.status == "completed" and r.conclusion != "success":
        return f"it concluded {r.conclusion}"
    line = lineage(r.head_sha)
    if line is None:
        return "its commit is not a front change and a next one, each merged"
    if not landed(line.front):
        return f"the front change {line.front[:10]} it was built on has not landed"
    if not in_change(line.next):
        return f"it built {line.next[:10]}, which is not in the change under test"
    if r.tree != tree:
        why = differs(r)
        if why is not None:
            return f"it built the tree {r.tree[:10]}: {why}"
    return None


def choose_early(runs: list[EarlyRun], tree: str, refuse: Callable[[EarlyRun], str | None]) -> tuple[EarlyRun | None, list[str]]:
    """The admissible early build to take, and why others were refused: a finished one before one still going, then one of
    the very tree under test before one that differs in documentation, then the newest."""
    reasons: list[str] = []
    good: list[EarlyRun] = []
    for r in sorted(runs, key=lambda r: r.run_id, reverse=True):
        why = refuse(r)
        if why is None:
            good.append(r)
        else:
            reasons.append(f"run {r.run_id}: {why}")
    good.sort(key=lambda r: (r.status != "completed", r.tree != tree))      # stable: newest first within each
    return (good[0] if good else None), reasons


def input_refusal(run: EarlyRun, repo: str, head: str, build: str | None) -> str | None:
    """None when an early build may start from this run's store. `build`: the conclusion of the run's build job."""
    if run.run_repo != repo or run.head_repo != repo:
        return f"a run of {run.run_repo} on a commit in {run.head_repo}"
    if run.workflow != WORKFLOW:
        return f"a run of the workflow {run.workflow}"
    if run.event != "pull_request":
        return f"a {run.event} run"
    if run.head_sha != head:
        return f"a run on {run.head_sha[:10]}, not on {head[:10]}"
    if build != "success":
        return f"its build job concluded {build}"
    return None


def gh_json(path: str) -> Any:
    out = subprocess.run(["gh", "api", path], capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise RuntimeError(f"gh api {path}: {out.stderr.strip()}")
    return json.loads(out.stdout)


def candidates(repo: str, name: str) -> list[Candidate]:
    arts = gh_json(f"repos/{repo}/actions/artifacts?name={name}&per_page=100")["artifacts"]
    out: list[Candidate] = []
    for a in arts:
        wr = a.get("workflow_run") or {}
        run = gh_json(f"repos/{repo}/actions/runs/{wr['id']}")
        head_repo = (run.get("head_repository") or {}).get("full_name")
        out.append(Candidate(a["id"], a["name"], bool(a["expired"]), a["created_at"], run["id"],
                             run["repository"]["full_name"], head_repo, run["event"], run["conclusion"],
                             run["head_sha"], run["path"]))
    return out


def landed_on(repo: str, main: str) -> Callable[[str], bool]:
    def landed(sha: str) -> bool:
        status = gh_json(f"repos/{repo}/compare/{sha}...{main}")["status"]
        return status in ("ahead", "identical")
    return landed


def same_lean(commit: str, cwd: str | None = None) -> list[str]:
    """The trees whose Lean build is that of `commit`'s tree, the commit's own first: it and its first parents, back to the
    last landing that the Lean checks run for, or to where a shallow checkout's history ends."""
    trees = [git("rev-parse", f"{commit}^{{tree}}", cwd=cwd)]
    here = git("rev-parse", f"{commit}^{{commit}}", cwd=cwd)
    while True:
        # `%P` is empty for the first commit and for the last of a shallow checkout.
        before = git("log", "-1", "--format=%P", here, cwd=cwd).split()[:1]
        if not before:
            return trees
        paths = [p for p in git("diff", "--name-only", "--no-renames", "-z", before[0], here, cwd=cwd).split("\0") if p]
        if change_routes.suites(paths).lean:
            return trees
        here = before[0]
        tree = git("rev-parse", f"{here}^{{tree}}", cwd=cwd)
        if tree not in trees:
            trees.append(tree)


def find_first(trees: list[str], look: Callable[[str], list[str]]) -> list[str]:
    """What `look` says of the first tree that has a store to restore; if none has, what it says of the first tree."""
    said: list[list[str]] = []
    for tree in trees:
        said.append(look(tree))
        if "found=true" in said[-1]:
            return [*said[-1], f"tree={tree}"]
    return [*said[0], f"tree={trees[0]}"]


def find(repo: str, tree: str, prefix: str, main: str) -> list[str]:
    name = artifact_name(tree, prefix)
    try:
        chosen, reasons = choose(candidates(repo, name), repo, landed_on(repo, main))
    except (RuntimeError, KeyError, TypeError, json.JSONDecodeError) as e:
        flat = " ".join(str(e).split())   # one line: the lines go to $GITHUB_OUTPUT
        return ["found=false", f"name={name}", f"reason=API error, falling back: {flat[:300]}"]
    refused = " ".join("; ".join(reasons).split())
    if chosen is None:
        why = f"none admissible ({refused})" if reasons else "no artifact for this tree"
        return ["found=false", f"name={name}", f"reason={why}"]
    note = f"from run {chosen.run_id}" + (f" (refused: {refused})" if reasons else "")
    return ["found=true", f"run={chosen.run_id}", f"name={name}", f"reason={note}"]


def run_of(j: Any) -> EarlyRun:
    return EarlyRun(j["id"], j["repository"]["full_name"], (j.get("head_repository") or {}).get("full_name"), j["event"],
                    j["path"], j["status"], j["conclusion"], j["head_sha"], j["head_commit"]["tree_id"], j["head_branch"] or "")


def made_for(branch: str) -> int | None:
    """The change that an early build's branch names: shadow/<front>-<next>-<id> (scripts/integrate.py)."""
    m = re.fullmatch(r"shadow/\d+-(\d+)-[0-9a-f]+", branch)
    return int(m.group(1)) if m else None


def git(*args: str, cwd: str | None = None) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True, cwd=cwd).stdout.strip()


def differs_here(tree: str, cwd: str | None = None) -> Callable[[EarlyRun], str | None]:
    """`differs` for `early_refusal`, in the checkout under test: HEAD is the merge of the change into its base, HEAD^1.
    The commit is fetched and its tree compared with GitHub's record; the two trees are then compared whole."""
    def differs(r: EarlyRun) -> str | None:
        try:
            if git("rev-parse", "HEAD^{tree}", cwd=cwd) != tree:
                return "the checkout isn't the tree under test"
            git("fetch", "-q", "--no-tags", "--depth=1", "origin", r.head_sha, cwd=cwd)
            if git("rev-parse", f"{r.head_sha}^{{tree}}", cwd=cwd) != r.tree:
                return "its commit has another tree than its run"
            return early_docs.refusal(early_docs.difference(r.tree, tree, cwd), early_docs.difference("HEAD^1", "HEAD", cwd))
        except (subprocess.CalledProcessError, ValueError) as e:
            return f"it couldn't be compared: {' '.join(str(e).split())[:200]}"     # the others may still do
    return differs


def early_runs(repo: str) -> list[EarlyRun]:
    """The newest runs of shadow.yml: an early build is for the next landing, so an old one is of no use."""
    return [run_of(j) for j in gh_json(f"repos/{repo}/actions/workflows/{Path(SHADOW_WORKFLOW).name}/runs?per_page=30")["workflow_runs"]]


def lineage_in(repo: str) -> Callable[[str], Lineage | None]:
    def parents(sha: str) -> list[str]:
        return [p["sha"] for p in gh_json(f"repos/{repo}/git/commits/{sha}")["parents"]]

    def lineage(sha: str) -> Lineage | None:
        top = parents(sha)
        below = parents(top[0]) if len(top) == 2 else []
        return Lineage(below[1], top[1]) if len(below) == 2 else None
    return lineage


def find_early(repo: str, tree: str, head: str, pr: int, main: str, wait: float, say: Callable[[str], None]) -> list[str]:
    name = shadow_name(tree)
    differs = differs_here(tree)
    deadline = time.monotonic() + wait
    try:
        lineage, landed, in_change = lineage_in(repo), landed_on(repo, main), landed_on(repo, head)
        waited: int | None = None
        while True:
            chosen, reasons = choose_early([r for r in early_runs(repo) if made_for(r.branch) == pr], tree,
                                           lambda r: early_refusal(r, repo, tree, lineage, landed, in_change, differs))
            if chosen is None:
                why = "none admissible (" + "; ".join(reasons) + ")" if reasons else "none for this change"
                return ["found=false", f"name={name}", f"reason={' '.join(why.split())}"]
            name = shadow_name(chosen.tree)
            if chosen.status == "completed":
                arts = gh_json(f"repos/{repo}/actions/runs/{chosen.run_id}/artifacts?per_page=100")["artifacts"]
                store = next((a for a in arts if a["name"] == name and not a["expired"]), None)
                if store is None:
                    return ["found=false", f"name={name}", f"reason=run {chosen.run_id} has no store left"]
                return ["found=true", f"run={chosen.run_id}", f"name={name}", f"artifact={store['id']}",
                        "reason=" + ("" if chosen.tree == tree else early_docs.DOCUMENTATION_ONLY)]
            if chosen.run_id != waited and wait > 0:
                waited = chosen.run_id
                say(f"waiting={waited}")
            while run_of(gh_json(f"repos/{repo}/actions/runs/{chosen.run_id}")).status != "completed":
                if time.monotonic() >= deadline:
                    return ["found=false", f"name={name}", f"reason=run {chosen.run_id} still going after {wait:.0f} s"]
                time.sleep(10)
    except (RuntimeError, KeyError, TypeError, IndexError, ValueError) as e:
        return ["found=false", f"name={name}", f"reason=API error, building without: {' '.join(str(e).split())[:300]}"]


def check_input(repo: str, run_id: int, head: str) -> int:
    run = run_of(gh_json(f"repos/{repo}/actions/runs/{run_id}"))
    jobs = gh_json(f"repos/{repo}/actions/runs/{run_id}/jobs?per_page=100")["jobs"]
    why = input_refusal(run, repo, head, next((j["conclusion"] for j in jobs if j["name"] == "build"), None))
    print(f"store-artifact: run {run_id}: {why or 'may be started from'}")
    return 0 if why is None else 1


def self_test_early() -> int:
    """I11 K8: each condition of an early build's admission, one broken at a time."""
    repo, tree = "o/r", "c" * 40
    front, nxt = "f" * 40, "e" * 40
    ok = EarlyRun(5, repo, repo, "push", SHADOW_WORKFLOW, "completed", "success", "a" * 40, tree, "shadow/1-2-abc")
    lines: dict[str, Lineage | None] = {"a" * 40: Lineage(front, nxt), "1" * 40: None, "2" * 40: Lineage("9" * 40, nxt),
                                        "3" * 40: Lineage(front, "9" * 40)}
    asked: list[str] = []

    def lineage(sha: str) -> Lineage | None:
        asked.append(sha)
        return lines[sha]

    other, docs = "d" * 40, "7" * 40       # a tree with other sources, and one with other documents
    compared: list[str] = []

    def differs(r: EarlyRun) -> str | None:
        compared.append(r.tree)
        return None if r.tree == docs else "Cleap/A.lean differs, which is lean"

    def refuse(r: EarlyRun) -> str | None:
        return early_refusal(r, repo, tree, lineage, lambda s: s == front, lambda s: s == nxt, differs)
    assert refuse(ok) is None
    going = replace(ok, run_id=7, status="in_progress", conclusion=None)
    assert refuse(going) is None
    cheap = [("a fork's commit", replace(ok, head_repo="mallory/r")), ("no head repository", replace(ok, head_repo=None)),
             ("another repository's run", replace(ok, run_repo="mallory/r")),
             ("another workflow's run", replace(ok, workflow=".github/workflows/evil.yml")),
             ("a run of ci.yml", replace(ok, workflow=WORKFLOW)), ("a manual run", replace(ok, event="workflow_dispatch")),
             ("a red build", replace(ok, conclusion="failure")),
             ("a cancelled build", replace(ok, conclusion="cancelled"))]
    asked.clear()
    for what, r in cheap:
        assert refuse(r) is not None and refuse(replace(r, tree=docs)) is not None, f"admitted {what}"
    assert asked == [], "the API was asked about a run refused on its own record"
    dear = [("a commit of another shape", replace(ok, head_sha="1" * 40)),
            ("a front change that didn't land", replace(ok, head_sha="2" * 40)),
            ("another change's build of the same tree", replace(ok, head_sha="3" * 40))]
    for what, r in dear:
        assert refuse(r) is not None and refuse(replace(r, tree=docs)) is not None, f"admitted {what}"
    # The trees are compared only when they aren't the same, and only of a run that passed all the rest.
    assert compared == [] and refuse(replace(ok, tree=docs)) is None and refuse(replace(going, tree=docs)) is None
    assert refuse(replace(ok, tree=other)) == "it built the tree dddddddddd: Cleap/A.lean differs, which is lean"
    assert compared == [docs, docs, other]
    red = replace(ok, run_id=9, conclusion="failure")
    assert choose_early([ok, going, red], tree, refuse) == (ok, ["run 9: it concluded failure"])
    assert choose_early([going, red], tree, refuse)[0] == going and choose_early([red], tree, refuse)[0] is None
    newer_docs, older_docs = replace(ok, run_id=8, tree=docs), replace(ok, run_id=4, tree=docs)
    assert choose_early([newer_docs, ok, older_docs], tree, refuse)[0] == ok, "the very tree goes first"
    assert choose_early([going, older_docs, newer_docs], tree, refuse)[0] == newer_docs, "a finished one goes first"
    assert choose_early([replace(ok, tree=other)], tree, refuse)[0] is None
    assert [made_for(b) for b in ("shadow/411-409-914fff80", "shadow/411-409", "claude/411-409-914fff80", "")] == [409, None, None, None]
    # What an early build may start from.
    src = EarlyRun(3, repo, repo, "pull_request", WORKFLOW, "in_progress", None, front, "b" * 40, "claude/x")
    assert input_refusal(src, repo, front, "success") is None
    bad = [input_refusal(replace(src, head_repo="mallory/r"), repo, front, "success"),
           input_refusal(replace(src, workflow=SHADOW_WORKFLOW), repo, front, "success"),
           input_refusal(replace(src, event="push"), repo, front, "success"),
           input_refusal(src, repo, nxt, "success"), input_refusal(src, repo, front, None),
           input_refusal(src, repo, front, "failure")]
    assert None not in bad, bad
    return len(cheap) + len(dear) + len(bad) + 1 + self_test_differs()


def self_test_differs() -> int:
    """In real repositories, as in the build job: a shallow checkout of GitHub's merge, and the early build's commit
    fetched from the origin."""
    refused = 0
    with tempfile.TemporaryDirectory() as d:
        origin, here = Path(d) / "origin", Path(d) / "here"
        origin.mkdir()
        o = str(origin)

        def commit(files: dict[str, str]) -> str:
            for p, text in files.items():
                (origin / p).parent.mkdir(parents=True, exist_ok=True)
                (origin / p).write_text(text)
            git("add", "-A", cwd=o)
            git(*ME, "commit", "-qm", "x", "--allow-empty", cwd=o)
            return git("rev-parse", "HEAD", cwd=o)

        def merge(first: str, second: str) -> str:
            git("checkout", "-q", "--detach", first, cwd=o)
            git(*ME, "merge", "-q", "--no-ff", "-m", "m", second, cwd=o)
            return git("rev-parse", "HEAD", cwd=o)
        git("init", "-q", cwd=o)
        git("config", "uploadpack.allowAnySHA1InWant", "true", cwd=o)      # as GitHub does
        base = commit({"Cleap/A.lean": "a", "Cleap/B.lean": "b", "doc/D.md": "d", "scripts/change_routes.py": "p"})
        for what, front, own, meanwhile, want in (
                ("a document landed", {"Cleap/A.lean": "a2"}, {"Cleap/B.lean": "b2"}, {"doc/N.md": "n", "doc/D.md": "d2"}, None),
                ("a source landed", {"Cleap/A.lean": "a2"}, {"Cleap/B.lean": "b2"}, {"doc/N.md": "n", "Cleap/C.lean": "c"},
                 "Cleap/C.lean differs, which is lean"),
                ("the change edits the policy", {"Cleap/A.lean": "a2"}, {"scripts/change_routes.py": "p2"}, {"doc/N.md": "n"},
                 "the change under test touches scripts/change_routes.py")):
            git("checkout", "-q", "--detach", base, cwd=o)
            front_head = commit(front)
            git("checkout", "-q", "--detach", base, cwd=o)
            own_head = commit(own)
            early = merge(merge(base, front_head), own_head)
            landed = merge(base, front_head)
            main = commit(meanwhile)
            assert landed != main
            tested = merge(main, own_head)
            git("branch", "-f", "tested", tested, cwd=o)
            h = f"{here}-{what.replace(' ', '-')}"
            git("clone", "-q", "--depth=2", "--branch=tested", f"file://{o}", h)
            tree = git("rev-parse", "HEAD^{tree}", cwd=h)
            r = EarlyRun(1, "o/r", "o/r", "push", SHADOW_WORKFLOW, "completed", "success", early,
                         git("rev-parse", f"{early}^{{tree}}", cwd=o), "shadow/1-2-abc")
            assert differs_here(tree, h)(r) == want, (what, differs_here(tree, h)(r))
            assert differs_here(tree, h)(replace(r, tree=tree)) == "its commit has another tree than its run"
            assert differs_here(r.tree, h)(r) == "the checkout isn't the tree under test"
            assert git("rev-parse", "HEAD^1", "HEAD^{tree}", cwd=h).split() == [main, tree], "the checkout was changed"
            refused += want is not None
            gone = differs_here(tree, h)(replace(r, head_sha="0" * 40))
            assert gone is not None and gone.startswith("it couldn't be compared"), gone
    return refused


def self_test_same_lean() -> None:
    """The store is looked for past landings that build no Lean, and never past one that does."""
    with tempfile.TemporaryDirectory() as d:
        repo = f"{d}/r"
        git("init", "-q", "-b", "main", repo)

        def commit(path: str, text: str) -> str:
            f = Path(repo) / path
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(text)
            git("add", "-A", cwd=repo)
            git(*ME, "commit", "-q", "-m", path, cwd=repo)
            return git("rev-parse", "HEAD", cwd=repo)

        def tree_of(c: str) -> str:
            return git("rev-parse", f"{c}^{{tree}}", cwd=repo)
        first = commit("Cleap/A.lean", "a")
        lean = commit("Cleap/A.lean", "b")
        agda = commit("agda/src/A.agda", "a")
        git("checkout", "-q", "-b", "side", lean, cwd=repo)
        side = commit("doc/x.md", "x")
        git("checkout", "-q", "main", cwd=repo)
        git(*ME, "merge", "-q", "--no-ff", "-m", "docs", side, cwd=repo)
        docs = git("rev-parse", "HEAD", cwd=repo)
        assert same_lean(docs, repo) == [tree_of(c) for c in (docs, agda, lean)]
        assert same_lean(lean, repo) == [tree_of(lean)] and same_lean(first, repo) == [tree_of(first)]
        workflow = commit(".github/workflows/ci.yml", "x")
        assert same_lean(workflow, repo) == [tree_of(workflow)]
        # A shallow checkout: the search ends with the history.
        git("clone", "-q", "--depth", "2", "-b", "side", f"file://{repo}", f"{d}/s")
        assert same_lean(side, f"{d}/s") == [tree_of(side), tree_of(lean)]
        git("clone", "-q", "--depth", "1", "-b", "side", f"file://{repo}", f"{d}/t")
        assert same_lean(side, f"{d}/t") == [tree_of(side)]
    no, yes = ["found=false", "reason=no artifact"], ["found=true", "run=1"]
    asked: list[str] = []

    def look(t: str) -> list[str]:
        asked.append(t)
        return yes if t in ("b", "c") else no
    assert find_first(["a", "b", "c"], look) == [*yes, "tree=b"] and asked == ["a", "b"]
    assert find_first(["a", "d"], look) == [*no, "tree=a"]


def ci_yml_rules(ci: str, shadow: str) -> None:
    """The workflows ask as the rule supposes: only a pull request's build looks for an early build, and `main`'s run
    restores nothing but `main`'s own caches (Tim's second safeguard, 22 December)."""
    steps = {m.group(1): m.group(0) for m in re.finditer(r"^      - name: (.*)\n(?:(?!      - |  \S).*\n)*", ci, re.M)}
    only_pr = "steps.keys.outputs.ispr == 'true'"
    readers = [n for n, s in steps.items() if "store-artifact.py find" in s]
    assert readers == ["Find the store published for the base's tree"], readers
    readers.insert(0, "Look for an early build of this change, beside the ordinary one")
    for n in (*readers, "Restore the PR's own Lake store"):
        cond = re.search(r"^        if: (.*)$", steps[n], re.M)
        assert cond and only_pr in cond.group(1) and "||" not in cond.group(1), f"ci.yml: {n!r} may run for main"
    # The early build is looked for by one background command, whose directory only the race reads (I12 L5).
    assert "find-early" not in ci and ci.count("early_build.py fetch") == 1
    assert re.search(r"early_build\.py fetch(?:.*\\\n)*.* &$", steps[readers[0]], re.M), "ci.yml waits for an early build"
    assert ci.count("early_build.py race") == 1 and "early_build.py race" in steps["Build"]
    order = [ci.index(f"- name: {n}\n") for n in (readers[0], readers[1], "Restore main's Lake store for this base", "Build")]
    assert order == sorted(order), "the ordinary stores are restored beside the look-up"
    assert "store-artifact.py shadow-name" in shadow and "store-artifact.py name" not in shadow
    assert "actions/cache" not in shadow, "an early build must not write a cache"
    assert shadow.count("store-artifact.py check-input") == 1 and shadow.index("check-input") < shadow.index("download-artifact")


def self_test() -> int:
    """T4 and the other refusals, on simulated API records."""
    repo = "o/r"
    ok = Candidate(1, "n", False, "2026-12-21T10:00:00Z", 10, repo, repo, "pull_request", "success", "a" * 40, WORKFLOW)
    landed_shas = {"a" * 40}

    def landed(sha: str) -> bool:
        return sha in landed_shas
    assert refusal(ok, repo, landed) is None
    assert refusal(replace(ok, event="push"), repo, landed) is None
    cases: list[tuple[str, Candidate]] = [
        ("expired", replace(ok, expired=True)),
        ("a fork's head (T4)", replace(ok, head_repo="mallory/r")),
        ("a head repository the API omits", replace(ok, head_repo=None)),
        ("another repository's run", replace(ok, run_repo="mallory/r")),
        ("a red run", replace(ok, conclusion="failure")),
        ("a run still going", replace(ok, conclusion=None)),
        ("a cancelled run", replace(ok, conclusion="cancelled")),
        ("a workflow_dispatch run", replace(ok, event="workflow_dispatch")),
        ("another workflow's run", replace(ok, workflow=".github/workflows/audit-full.yml")),
        ("an early build, whatever landed (I11 T5)", replace(ok, event="push", workflow=SHADOW_WORKFLOW)),
        ("a head that did not land (T4: a closed pull request)", replace(ok, head_sha="b" * 40)),
    ]
    for what, c in cases:
        assert refusal(c, repo, landed) is not None, f"admitted {what}"
    # I11 T5: an early build's store has a name of its own, which `find` never asks for, and one reader.
    tree = "c" * 40
    assert shadow_name(tree) != artifact_name(tree) and not shadow_name(tree).startswith("lakestore")
    root = Path(__file__).resolve().parent.parent
    ci_yml_rules((root / WORKFLOW).read_text(), (root / SHADOW_WORKFLOW).read_text())
    early = self_test_early()
    self_test_same_lean()
    for f in [*(root / ".github").rglob("*.yml"), *(root / "scripts").glob("*.py"), *(root / "scripts").glob("*.sh")]:
        if f.name not in ("shadow.yml", Path(__file__).name):
            assert SHADOW_PREFIX not in f.read_text() and "shadow-name" not in f.read_text(), f"{f} names an early build's store"
    # The newest admissible wins; refused newer ones are reported.
    fork_newer = replace(ok, artifact_id=2, created_at="2026-12-21T11:00:00Z", run_id=11, head_repo="mallory/r")
    older = replace(ok, artifact_id=3, created_at="2026-12-21T09:00:00Z", run_id=9)
    chosen, reasons = choose([older, fork_newer, ok], repo, landed)
    assert chosen == ok and reasons == ["run 11: produced by a run on a head in mallory/r"], (chosen, reasons)
    assert choose([fork_newer], repo, landed)[0] is None
    assert choose([], repo, landed) == (None, [])
    # A fork never asks the landed question (no API call on its behalf).
    asked: list[str] = []

    def spy(sha: str) -> bool:
        asked.append(sha)
        return True
    refusal(replace(ok, head_repo="mallory/r"), repo, spy)
    assert asked == []
    print(f"store-artifact: self-test passed ({len(cases)} refusals, choice by recency; early builds: {early})")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("find")
    f.add_argument("--repo", required=True)
    which = f.add_mutually_exclusive_group(required=True)
    which.add_argument("--tree")
    which.add_argument("--base")
    f.add_argument("--prefix", default=PREFIX)
    f.add_argument("--main", default="main")
    nm = sub.add_parser("name")
    nm.add_argument("--tree", required=True)
    sn = sub.add_parser("shadow-name")
    sn.add_argument("--tree", required=True)
    fe = sub.add_parser("find-early")
    fe.add_argument("--repo", required=True)
    fe.add_argument("--tree", required=True)
    fe.add_argument("--head", required=True)
    fe.add_argument("--pr", type=int, required=True)
    fe.add_argument("--main", default="main")
    fe.add_argument("--wait", type=float, default=0.0)
    ck = sub.add_parser("check-input")
    ck.add_argument("--repo", required=True)
    ck.add_argument("--run", type=int, required=True)
    ck.add_argument("--head", required=True)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    for h in (getattr(args, "tree", None), getattr(args, "head", None)):
        if h is not None and not re.fullmatch("[0-9a-f]{40}", h):
            print(f"store-artifact: not a hash: {h}", file=sys.stderr)
            return 2
    if args.cmd == "check-input":
        return check_input(args.repo, args.run, args.head)
    if args.cmd == "name":
        print(artifact_name(args.tree))
    elif args.cmd == "shadow-name":
        print(shadow_name(args.tree))
    elif args.cmd == "find-early":
        print("\n".join(find_early(args.repo, args.tree, args.head, args.pr, args.main, args.wait, lambda s: print(s, flush=True))))
    else:
        trees = [args.tree] if args.base is None else same_lean(args.base)
        print("\n".join(find_first(trees, lambda t: find(args.repo, t, args.prefix, args.main))))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
