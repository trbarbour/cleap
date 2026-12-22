#!/usr/bin/env python3
"""Find the Lake store published for a tree, and decide whether a run may restore it (step I7.3,
doc/TASK-I7.md K5, K6, K7; doc/CHECKS.md CB2).

A green build job uploads its pruned Lake store as one artifact named by the hash of the tree it built,
`lakestore-v3-Linux-X64-tree-<tree>.tar.zst` (K5). A later run asks for the artifact of a tree (a pull request run:
its base's tree; `main`'s run: its own tree) and restores it only when the producing run
  - is a run of ci.yml, in this repository, on a head in this repository (the repository is public: a run on a fork's
    pull request runs here too, with the fork's workflow file, and could upload any name),
  - concluded success (every job green, so the build that wrote the store passed `--wfail`),
  - and tested a head that is now an ancestor of `main` (it landed, or it is `main`).
Refusals and API errors are not failures: the run then falls back to `main`'s cache, as before (K7),
and says so.

Usage:
    scripts/store-artifact.py find --repo OWNER/NAME --tree TREE [--prefix PREFIX] [--main main]
    scripts/store-artifact.py name --tree TREE
    scripts/store-artifact.py shadow-name --tree TREE      (I11 K6: a store that nothing may read)
    scripts/store-artifact.py --self-test

`find` prints `found=true|false`, `run=<id>`, `name=<artifact name>` and `reason=<text>` lines, ready
for `$GITHUB_OUTPUT`, and exits 0; it exits 2 on bad arguments. Needs `gh` (GH_TOKEN in Actions).
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections.abc import Callable
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Final

GOOD_EVENTS: Final = ("pull_request", "push")
WORKFLOW: Final = ".github/workflows/ci.yml"
# The store's namespace, as in ci.yml's cache keys (CB1). The tree hash already fixes the toolchain (the file
# lean-toolchain is in the tree); the runner's OS and architecture are part of the name, as in the cache keys.
PREFIX: Final = "lakestore-v3-Linux-X64"
# I11 K6: the shadow runs' workflow and the name of their store. Nothing reads one: no reader asks for the name, and
# `refusal` admits only runs of ci.yml whose head has landed.
SHADOW_WORKFLOW: Final = ".github/workflows/shadow.yml"
SHADOW_PREFIX: Final = "shadowstore-v3-Linux-X64"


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
        ("a shadow run, whatever landed (I11 T5)", replace(ok, event="push", workflow=SHADOW_WORKFLOW)),
        ("a head that did not land (T4: a closed pull request)", replace(ok, head_sha="b" * 40)),
    ]
    for what, c in cases:
        assert refusal(c, repo, landed) is not None, f"admitted {what}"
    # I11 T5: a shadow run's store has a name that no reader asks for, and its workflow writes no cache.
    tree = "c" * 40
    assert shadow_name(tree) != artifact_name(tree) and not shadow_name(tree).startswith("lakestore")
    root = Path(__file__).resolve().parent.parent
    shadow = (root / SHADOW_WORKFLOW).read_text()
    assert "store-artifact.py shadow-name" in shadow and "store-artifact.py name" not in shadow
    assert "actions/cache" not in shadow, "a shadow run must not write a cache"
    for f in [*(root / ".github").rglob("*.yml"), *(root / "scripts").glob("*.py"), *(root / "scripts").glob("*.sh")]:
        if f.name not in ("shadow.yml", Path(__file__).name):
            assert SHADOW_PREFIX not in f.read_text() and "shadow-name" not in f.read_text(), f"{f} names a shadow's store"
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
    print(f"store-artifact: self-test passed ({len(cases)} refusals, choice by recency)")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("find")
    f.add_argument("--repo", required=True)
    f.add_argument("--tree", required=True)
    f.add_argument("--prefix", default=PREFIX)
    f.add_argument("--main", default="main")
    nm = sub.add_parser("name")
    nm.add_argument("--tree", required=True)
    sn = sub.add_parser("shadow-name")
    sn.add_argument("--tree", required=True)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    if len(args.tree) != 40 or any(ch not in "0123456789abcdef" for ch in args.tree):
        print(f"store-artifact: not a tree hash: {args.tree}", file=sys.stderr)
        return 2
    if args.cmd == "name":
        print(artifact_name(args.tree))
    elif args.cmd == "shadow-name":
        print(shadow_name(args.tree))
    else:
        print("\n".join(find(args.repo, args.tree, args.prefix, args.main)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
