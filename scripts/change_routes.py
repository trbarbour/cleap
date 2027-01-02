#!/usr/bin/env python3
"""Which checks a change needs, by the paths it touches (step CA0, doc/TASK-CA0.md; CD1 in doc/CHECKS.md).

This is the one policy. Its readers: ci.yml (the jobs `changes` and `all green`), scripts/integrate.py (whether a change
must be tested on the current `main`, and whether it has a Lean build to share) and scripts/main_checks.py.

Two questions are kept apart:
  - *Which suites does CI run?* `suites`: Lean's, Agda's, both, or none for documentation.
  - *Must the change be tested on the current `main` before it lands?* `needs_integration`: yes, unless it is
    documentation only. A change to Agda alone is code, though it needs no Lean build.

A path is one of (`kind_of`):
  docs    under doc/, or Markdown at the root of the repository; by a list of suffixes, and never a literate source
  lean    the Lean library, its audits, its build files, and scripts/
  agda    everything under agda/, whatever its name: a Markdown file there may be a test's input or a literate source
  shared  CI's workflows and actions, and the scripts that decide what runs and what lands: both suites
  unknown anything else, a path at the root that nobody has listed among them: both suites
An `.agda` file outside agda/, or a Lean file inside it, is `unknown`: it isn't where its own suite would look.

The split is sound because CI's Agda job reads nothing outside agda/ (agda/scripts/check.sh refuses links), and no Lean
job reads anything in it. Every list of paths names both sides of a rename or a move. A list that is empty, or that may
be cut short, is given as None and needs everything.

Usage:
    change_routes.py changes --event EVENT [--before COMMIT]   ci.yml, job `changes`: HEAD against HEAD^1
    change_routes.py verdict                                   ci.yml, job `all green`: reads $NEEDS
    change_routes.py classify PATH...                          prints the kind of each path
    change_routes.py --self-test
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal

Kind = Literal["docs", "lean", "agda", "shared", "unknown"]

DOC_SUFFIXES: Final = (".md", ".txt", ".svg", ".png")
# `X.lagda.md` is a source of X, whatever its last suffix.
AGDA_SOURCE: Final = re.compile(r"\.(agda|lagda|agda-lib)(\.|$)")
LEAN_SOURCE: Final = re.compile(r"(\.lean$|(^|/)(lakefile\.toml|lake-manifest\.json|lean-toolchain)$)")
LEAN_ROOTS: Final = ("Audit/", "AuditFixtures/", "Cleap/", "CleapCompat/", "Experiments/", "KicsLean/", "lists/", "scripts/")
SHARED_ROOTS: Final = (".github/",)
# What decides which checks run, or what lands, for every host.
SHARED_FILES: Final = frozenset({"scripts/change_routes.py", "scripts/integrate.py", "scripts/integration_record.py",
                                 "scripts/main_checks.py"})


def kind_of(path: str) -> Kind:
    if path in SHARED_FILES or path.startswith(SHARED_ROOTS):
        return "shared"
    if path.startswith("agda/"):
        return "unknown" if LEAN_SOURCE.search(path) else "agda"
    if AGDA_SOURCE.search(path):
        return "unknown"
    if path.startswith(LEAN_ROOTS):
        return "lean"
    if path.startswith("doc/"):
        return "docs" if path.endswith(DOC_SUFFIXES) else "unknown"
    if "/" not in path:
        if path.endswith(".md"):
            return "docs"
        if LEAN_SOURCE.search(path):
            return "lean"
    return "unknown"


@dataclass(frozen=True)
class Suites:
    lean: bool
    agda: bool

    @property
    def none(self) -> bool:
        return not self.lean and not self.agda


EVERYTHING: Final = Suites(lean=True, agda=True)


def suites(paths: Iterable[str] | None) -> Suites:
    """The suites that a change to `paths` needs; None: the list isn't known to be whole."""
    kinds = frozenset(map(kind_of, paths)) if paths is not None else frozenset()
    if not kinds or kinds & {"shared", "unknown"}:
        return EVERYTHING
    return Suites(lean="lean" in kinds, agda="agda" in kinds)


def needs_integration(paths: Iterable[str] | None) -> bool:
    return not suites(paths).none


def suites_for(event: str, paths: Iterable[str] | None) -> Suites:
    """What a run of ci.yml does. A push to `main` that changed documentation only runs the Lean suite, as it did before
    this step: it publishes the store for the new tree. Any event but these two runs everything."""
    if event == "pull_request":
        return suites(paths)
    if event == "push":
        s = suites(paths)
        return Suites(lean=True, agda=False) if s.none else s
    return EVERYTHING


# The verdict of `all green`.

ALWAYS: Final = ("changes", "scripts")
LEAN_JOBS: Final = ("build", "audit", "imports", "self-test")
AGDA_JOBS: Final = ("agda", "agda-roots", "agda-verdict")


def refusal(needs: Mapping[str, object]) -> str | None:
    """Why a run isn't green; None when it is. `needs`: the job's `toJSON(needs)`. A job that the routing asked for must
    have succeeded, and one that it left out must be skipped; a missing job or an unreadable answer is a refusal."""
    jobs = frozenset(ALWAYS + LEAN_JOBS + AGDA_JOBS)
    if frozenset(needs) != jobs:
        return f"unexpected jobs: {sorted(needs)}"
    result: dict[str, object] = {}
    outputs: dict[str, object] = {}
    for job, v in needs.items():
        if not isinstance(v, dict):
            return f"{job}: unreadable"
        result[job] = v.get("result")
        if job == "changes" and isinstance(v.get("outputs"), dict):
            outputs = v["outputs"]
    for job in ALWAYS:
        if result[job] != "success":
            return f"{job}: {result[job]}, must be success"
    wanted: dict[str, bool] = {}
    for suite in ("lean", "agda"):
        if outputs.get(suite) not in ("true", "false"):
            return f"changes: no answer for {suite}: {outputs.get(suite)!r}"
        wanted[suite] = outputs[suite] == "true"
    for suite, names in (("lean", LEAN_JOBS), ("agda", AGDA_JOBS)):
        for job in names:
            want = "success" if wanted[suite] else "skipped"
            if result[job] != want:
                return f"{job}: {result[job]}, must be {want}"
    return None


# git

def git(*args: str, cwd: str | None = None) -> str:
    """Raises CalledProcessError on any failure: the job `changes` is then red, and so is the verdict."""
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True, cwd=cwd).stdout


def changed(cwd: str | None = None) -> frozenset[str]:
    """What HEAD changes against its first parent. `--no-renames` lists a move by both paths, and a copy by the new one,
    which is all that a copy changes; `-z` leaves unusual names as they are."""
    out = git("diff", "--no-renames", "--name-only", "-z", "HEAD^1", "HEAD", cwd=cwd)
    return frozenset(p for p in out.split("\0") if p)


def paths_of_run(event: str, before: str | None, cwd: str | None = None) -> frozenset[str] | None:
    """The paths that a run is about; None when HEAD's first parent isn't what the event started from."""
    if event == "push" and git("rev-parse", "HEAD^1", cwd=cwd).strip() != before:
        return None     # several commits pushed at once, or a rewritten branch
    return changed(cwd) if event in ("pull_request", "push") else None


# ---------------------------------------------------------------------------------------------------------------

LEAN, AGDA, NONE = Suites(True, False), Suites(False, True), Suites(False, False)

# The table of doc/TASK-CA0.md, row by row. integrate.py's self-test runs the same list through its own reader.
FIXTURES: Final[tuple[tuple[str, tuple[str, ...] | None, Suites], ...]] = (
    ("documentation", ("doc/DESIGN.md", "doc/reports/REPORT-X.md", "README.md", "CLAUDE.md"), NONE),
    ("a resolution of a red run", ("doc/integration/red/0123.txt",), NONE),
    ("Lean source", ("Cleap/Core.lean",), LEAN),
    ("Lean source and its trace", ("Cleap/Core.lean", "doc/trace/X.md"), LEAN),
    ("the Lean pin", ("lean-toolchain",), LEAN),
    ("a Lean check", ("scripts/checks.d/200-X.sh",), LEAN),
    ("Agda source", ("agda/src/Smoke.agda",), AGDA),
    ("an Agda test", ("agda/test/refused/Postulate.agda",), AGDA),
    ("the Agda pin", ("agda/toolchain.nix",), AGDA),
    ("the Agda check", ("agda/scripts/check.sh",), AGDA),
    ("the inventory of the Agda study", ("agda/caf3/inventory/CA11A.tsv", "doc/trace/CA11A.md"), AGDA),
    ("an Agda module moved into documentation", ("agda/src/X.agda", "doc/X.md"), AGDA),
    ("a deleted Agda pin beside documentation", ("agda/toolchain.nix", "doc/trace/CA1.md"), AGDA),
    ("a literate Agda source in Markdown", ("agda/src/Coin.lagda.md",), AGDA),
    ("Markdown that may be test data", ("agda/test/expected.md",), AGDA),
    ("Markdown among the Lean fixtures", ("scripts/fixtures/x/expected.md",), LEAN),
    ("both hosts", ("Cleap/Core.lean", "agda/src/Smoke.agda"), EVERYTHING),
    ("moved from Lean into Agda", ("Cleap/Notes.txt", "agda/src/Notes.txt"), EVERYTHING),
    ("Lean code moved into documentation", ("scripts/x.py", "doc/x.md"), LEAN),
    ("Agda code moved into documentation", ("agda/src/X.lagda.md", "doc/X.md"), AGDA),
    ("a literate source in doc/", ("doc/Coin.lagda.md",), EVERYTHING),
    ("a script in doc/", ("doc/run.sh",), EVERYTHING),
    ("Agda source outside agda/", ("Cleap/X.agda",), EVERYTHING),
    ("Lean source inside agda/", ("agda/X.lean",), EVERYTHING),
    ("a workflow", (".github/workflows/ci.yml",), EVERYTHING),
    ("the restore action", (".github/actions/restore-build/action.yml",), EVERYTHING),
    ("this policy", ("scripts/change_routes.py",), EVERYTHING),
    ("the queue, beside documentation", ("scripts/integrate.py", "doc/CHECKS.md"), EVERYTHING),
    ("a new file at the root", ("flake.nix",), EVERYTHING),
    ("a new directory", ("rocq/X.v",), EVERYTHING),
    ("a name that only begins like a root", ("agdax/X.md",), EVERYTHING),
    ("no path", (), EVERYTHING),
    ("a list that may be cut short", None, EVERYTHING),
)

# The tracked files that no host owns. A new one is a decision: list it here, or give it a kind.
UNOWNED: Final = frozenset({".gitattributes", ".gitignore", "COPYING", "COPYING.EXCEPTION", "COPYING.LESSER"})


def needs_json(result: Mapping[str, str], lean: str | None, agda: str | None) -> dict[str, object]:
    out: dict[str, object] = {j: {"result": r, "outputs": {}} for j, r in result.items()}
    if "changes" in out:
        out["changes"] = {"result": result["changes"],
                          "outputs": {k: v for k, v in (("lean", lean), ("agda", agda)) if v is not None}}
    return out


def test_verdict() -> None:
    every = ALWAYS + LEAN_JOBS + AGDA_JOBS
    for s in (EVERYTHING, LEAN, AGDA, NONE):
        flags = ("true" if s.lean else "false", "true" if s.agda else "false")
        good = {j: "success" for j in ALWAYS} | {j: "success" if s.lean else "skipped" for j in LEAN_JOBS} \
            | {j: "success" if s.agda else "skipped" for j in AGDA_JOBS}
        assert refusal(needs_json(good, *flags)) is None, s
        for job in every:
            for bad in ("failure", "cancelled", "skipped", "success"):
                if bad != good[job]:   # a job that ran though it was left out is refused too
                    why = refusal(needs_json(good | {job: bad}, *flags))
                    assert why is not None and why.startswith(job), (s, job, bad, why)
            assert refusal(needs_json({j: r for j, r in good.items() if j != job}, *flags)) is not None, (s, job)
        assert refusal(needs_json(good | {"new": "success"}, *flags)) is not None
        for flag in (None, "", "yes"):
            assert refusal(needs_json(good, flag, flags[1])) is not None and refusal(needs_json(good, flags[0], flag)) is not None
        assert refusal({**needs_json(good, *flags), "build": "success"}) is not None
    # A classifier that failed leaves every job skipped: that isn't the documentation path.
    failed = {j: "skipped" for j in every} | {"changes": "failure", "scripts": "success"}
    assert refusal(needs_json(failed, None, None)) is not None


def test_git() -> None:
    """Real commits: renames, moves, copies, deletions and unusual names, as the job `changes` reads them."""
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)

        def put(path: str, text: str) -> None:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text)

        def commit(step: Callable[[], object]) -> None:
            step()
            git("add", "-A", cwd=d)
            git("-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "commit", "-qm", "x", cwd=d)

        git("init", "-q", cwd=d)
        body = "a line that makes git see the same file\n" * 20
        for p in ("Cleap/A.txt", "agda/src/B.agda", "agda/toolchain.nix", "scripts/c.py", "doc/D.md"):
            put(p, p + body)
        commit(lambda: None)

        def move(a: str, b: str) -> Callable[[], object]:
            def step() -> object:
                (root / b).parent.mkdir(parents=True, exist_ok=True)
                return (root / a).rename(root / b)
            return step

        cases: tuple[tuple[Callable[[], object], frozenset[str], Suites], ...] = (
            (move("Cleap/A.txt", "agda/src/A.txt"), frozenset({"Cleap/A.txt", "agda/src/A.txt"}), EVERYTHING),
            (move("scripts/c.py", "doc/c.md"), frozenset({"scripts/c.py", "doc/c.md"}), LEAN),
            (lambda: put("doc/B.md", (root / "agda/src/B.agda").read_text()), frozenset({"doc/B.md"}), NONE),   # a copy
            (lambda: put("agda/src/D.md", (root / "doc/D.md").read_text()), frozenset({"agda/src/D.md"}), AGDA),
            (lambda: (root / "agda/toolchain.nix").unlink(), frozenset({"agda/toolchain.nix"}), AGDA),
            (lambda: put("agda/src/Zwölf é.agda", "x"), frozenset({"agda/src/Zwölf é.agda"}), AGDA),
            (lambda: put('doc/quoted "x"\n.md', "x"), frozenset({'doc/quoted "x"\n.md'}), NONE),
        )
        for step, want, run in cases:
            commit(step)
            assert changed(d) == want and suites(changed(d)) == run, (changed(d), want)
        parent = git("rev-parse", "HEAD^1", cwd=d).strip()
        assert paths_of_run("push", parent, d) == changed(d) == paths_of_run("pull_request", None, d)
        # Two commits in one push, a new branch, and any other event: the last commit alone doesn't say what changed.
        older = git("rev-parse", "HEAD~2", cwd=d).strip()
        assert paths_of_run("push", older, d) is None and paths_of_run("push", "0" * 40, d) is None
        assert paths_of_run("push", None, d) is None and paths_of_run("workflow_dispatch", None, d) is None
        git("checkout", "-q", "--orphan", "alone", cwd=d)
        commit(lambda: None)
        for event in ("pull_request", "push"):   # no first parent to compare with: the job fails
            try:
                paths_of_run(event, parent, d)
            except subprocess.CalledProcessError:
                continue
            raise AssertionError(f"{event}: a commit without a parent was compared")


def job_names(workflow: str) -> frozenset[str]:
    """The jobs of a workflow file: the keys two spaces in, under `jobs:`."""
    return frozenset(re.findall(r"^  ([a-z-]+):$", workflow.split("\njobs:\n", 1)[1], re.M))


def job_text(workflow: str, job: str) -> str:
    m = re.search(rf"^  {re.escape(job)}:\n((?:    .*\n|\s*\n|  #.*\n)*)", workflow, re.M)
    assert m is not None, f"ci.yml: no job {job}"
    return "\n".join(l for l in m.group(1).splitlines() if not l.strip().startswith("#"))


def agda_parts(ci: str, check: str) -> tuple[str, ...]:
    """The parts of the Agda study's check: CI must run each of them, and each must be a function of the script. Part `roots`
    has jobs of its own in CI (`audit_jobs`)."""
    declared = re.findall(r"^PARTS=\((.*)\)$", check, re.M)
    listed = re.findall(r"^        part: \[(.*)\]$", job_text(ci, "agda"), re.M)
    assert len(declared) == 1 and len(listed) == 1, (declared, listed)
    parts, run = tuple(declared[0].split()), (*listed[0].split(", "), "roots")
    assert parts and len(set(parts)) == len(parts) and run == parts, f"check.sh has the parts {parts}, CI runs {run}"
    for part in parts:
        assert re.search(rf"^{re.escape(part)}\(\) \{{$", check, re.M), f"check.sh: no function {part}"
    return parts


def test_agda_parts(ci: str, check: str) -> None:
    parts = agda_parts(ci, check)
    last = parts[-2]
    for what, bad_ci, bad_check in (
            ("the script no longer audits the roots", ci, check.replace(" roots)\n", ")\n", 1)),
            ("a part that CI doesn't run", ci.replace(f", {last}]", "]"), check),
            ("a part that CI alone knows", ci, check.replace(f" {last} roots)\n", " roots)\n", 1)),
            ("a part without its function", ci, check.replace(f"\n{last}() {{\n", "\nother() {\n"))):
        assert (bad_ci, bad_check) != (ci, check), what
        try:
            agda_parts(bad_ci, bad_check)
        except AssertionError:
            continue
        raise AssertionError(f"not noticed: {what}")


def audit_jobs(ci: str, shares: str) -> None:
    """Part `roots` in CI: a machine for each share, and a job that judges all their evidence, whatever became of them. The
    verdict refuses evidence that is missing, stale or for other roots; what is held here is that it runs, and on what."""
    declared = re.findall(r"^SHARES: Final = \((.*)\)(?: +#.*)?$", shares, re.M)
    collect, judge = job_text(ci, "agda-roots"), job_text(ci, "agda-verdict")
    listed = re.findall(r"^        share: \[(.*)\]$", collect, re.M)
    assert len(declared) == 1 and listed == declared, (declared, listed)
    for text in (collect, judge):
        assert "exclude:" not in text and "continue-on-error" not in text and not re.search(r"^          ref:", text, re.M)
        assert not re.search(r"^ {6,}(- )?if:", text, re.M), "a step can be skipped"
        assert not re.search(r"lake|lean|actions/cache|(?<!agda/)scripts/", text, re.I)
    assert '\n        run: python3 agda/caf3/shares.py collect ${{ matrix.share }} "$RUNNER_TEMP/roots-${{ matrix.share }}.json"\n' in collect
    assert "\n          name: agda-roots-${{ matrix.share }}\n          path: ${{ runner.temp }}/roots-${{ matrix.share }}.json\n          if-no-files-found: error\n" in collect
    assert re.search(r"^    needs: \[changes, agda-roots\]$", judge, re.M)
    # `!cancelled()`: without it a share that failed would leave the verdict out, and what it says about the inventory.
    assert re.search(r"^    if: \$\{\{ !cancelled\(\) && needs\.changes\.outputs\.agda == 'true' \}\}$", judge, re.M)
    assert "\n          pattern: agda-roots-*\n          path: ${{ runner.temp }}/roots\n          merge-multiple: true\n" in judge
    # It compares with the start of the whole change (CAF5).
    assert re.search(r"^          fetch-depth: 2$", judge, re.M)
    assert """          EVENT: ${{ github.event_name }}
          BEFORE: ${{ github.event.before }}
""" in judge and """
          base=HEAD^1
          if [ "$EVENT" = push ]; then
            base=$BEFORE
""" in judge
    files = " ".join(f'"$RUNNER_TEMP/roots/roots-{n}.json"' for n in declared[0].split(", "))
    assert f'\n          python3 agda/caf3/shares.py verdict --base "$base" {files}\n' in judge + "\n"


def test_audit_jobs(ci: str, shares: str) -> None:
    audit_jobs(ci, shares)
    for what, old, new in (
            ("a share that nobody collects", "share: [1, 2, 3, 4]", "share: [1, 2, 3]"),
            ("a share left out", "        share: [1, 2, 3, 4]\n", "        share: [1, 2, 3, 4]\n        exclude: [{share: 2}]\n"),
            ("a share may fail", "  agda-roots:\n", "  agda-roots:\n    continue-on-error: true\n"),
            ("the verdict may fail", "  agda-verdict:\n", "  agda-verdict:\n    continue-on-error: true\n"),
            ("the verdict doesn't wait", "needs: [changes, agda-roots]", "needs: [changes]"),
            ("the verdict is left out if a share fails", "!cancelled() && ", ""),
            ("a share always collects the same", 'collect ${{ matrix.share }} "', 'collect 1 "'),
            ("evidence that isn't there is no error", "if-no-files-found: error\n          overwrite", "if-no-files-found: ignore\n          overwrite"),
            ("the verdict reads one file twice", "roots/roots-2.json", "roots/roots-1.json"),
            ("the inventory is compared with nothing", 'verdict --base "$base"', "verdict"),
            ("a push is compared with its last commit alone", "base=$BEFORE", "base=HEAD^1"),
            ("the verdict's step can be skipped", "      - name: Judge", "      - if: false\n        name: Judge"),
            ("a job reads another commit", "          sparse-checkout: agda\n          fetch-depth: 2\n", "          sparse-checkout: agda\n          fetch-depth: 2\n          ref: main\n")):
        assert ci.count(old) == 1, (what, ci.count(old))
        try:
            audit_jobs(ci.replace(old, new), shares)
        except AssertionError:
            continue
        raise AssertionError(f"not noticed: {what}")
    try:
        audit_jobs(ci, shares.replace("(1, 2, 3, 4)", "(1, 2, 3, 4, 5)", 1))
    except AssertionError:
        return
    raise AssertionError("not noticed: a fifth share that CI doesn't have")


def test_workflow(ci: str) -> None:
    """ci.yml is held to the policy: which job runs for which suite, what the verdict waits for, what Agda's job reads."""
    assert job_names(ci) == frozenset(ALWAYS + LEAN_JOBS + AGDA_JOBS + ("all-green",)), sorted(job_names(ci))
    for suite, names in (("lean", LEAN_JOBS), ("agda", AGDA_JOBS)):
        for job in names:
            if job != "agda-verdict":       # its condition says more: `audit_jobs`
                assert re.search(rf"^    if: needs\.changes\.outputs\.{suite} == 'true'$", job_text(ci, job), re.M), job
    for job in ALWAYS:
        assert not re.search(r"^    if:", job_text(ci, job), re.M), f"{job} must always run"
    # A changed policy isn't trusted to route its own change.
    route = job_text(ci, "changes")
    guard = re.search(r"grep -qE '(.*)' ", route)
    assert guard is not None and route.index("grep -qE") < route.index("change_routes.py changes")
    for path in ("scripts/change_routes.py", ".github/workflows/ci.yml", ".github/actions/restore-build/action.yml"):
        assert re.search(guard.group(1), path), path
    assert not re.search(guard.group(1), "agda/.github/x") and not re.search(guard.group(1), "doc/.github/x")
    verdict = job_text(ci, "all-green")
    needs = re.search(r"^    needs: \[(.*)\]$", verdict, re.M)
    assert needs is not None and frozenset(needs.group(1).split(", ")) == frozenset(ALWAYS + LEAN_JOBS + AGDA_JOBS)
    assert re.search(r"^    if: always\(\)$", verdict, re.M) and "change_routes.py verdict" in verdict
    agda = job_text(ci, "agda")
    assert not re.search(r"lake|lean|actions/cache|(?<!agda/)scripts/", agda, re.I) and "agda/scripts/check.sh ${{ matrix.part }}\n" in agda + "\n"
    assert "exclude:" not in agda and "continue-on-error" not in agda
    # No step can be skipped.
    assert not re.search(r"^ {6,}(- )?if:", agda, re.M) and not re.search(r"^          ref:", agda, re.M)
    for job in LEAN_JOBS + ("scripts",):
        assert "agda" not in job_text(ci, job).lower(), f"{job} mentions Agda"


def self_test() -> int:
    for name, paths, want in FIXTURES:
        assert suites(paths) == want, (name, suites(paths))
        assert needs_integration(paths) == (want != NONE), name
        assert suites_for("pull_request", paths) == want, name
        assert suites_for("push", paths) == (LEAN if want == NONE else want), name
        for event in ("workflow_dispatch", "schedule", ""):
            assert suites_for(event, paths) == EVERYTHING
    test_verdict()
    test_git()
    root = Path(__file__).resolve().parent.parent
    ci = (root / ".github/workflows/ci.yml").read_text()
    test_workflow(ci)
    test_agda_parts(ci, (root / "agda/scripts/check.sh").read_text())
    test_audit_jobs(ci, (root / "agda/caf3/shares.py").read_text())
    tracked = [p for p in git("ls-files", "-z", cwd=str(root)).split("\0") if p]
    unknown = {p for p in tracked if kind_of(p) == "unknown"}
    assert unknown <= UNOWNED, f"no kind for {sorted(unknown - UNOWNED)[:5]}: see UNOWNED"
    count = {k: sum(kind_of(p) == k for p in tracked) for k in ("docs", "lean", "agda", "shared", "unknown")}
    print(f"change_routes: self-test ok ({len(FIXTURES)} changes; tracked files by kind: {count})")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(prog="change_routes.py")
    sub = ap.add_subparsers(dest="command", required=True)
    c = sub.add_parser("changes")
    c.add_argument("--event", required=True)
    c.add_argument("--before", default=None)
    sub.add_parser("verdict")
    k = sub.add_parser("classify")
    k.add_argument("paths", nargs="+")
    args = ap.parse_args(argv)
    if args.command == "changes":
        paths = paths_of_run(args.event, args.before)
        for p in sorted(paths or ()):
            print(f"{kind_of(p):8}{p!r}", file=sys.stderr)
        s = suites_for(args.event, paths)
        print(f"lean={'true' if s.lean else 'false'}\nagda={'true' if s.agda else 'false'}")
        return 0
    if args.command == "verdict":
        needs = json.loads(os.environ["NEEDS"])
        why = refusal(needs) if isinstance(needs, dict) else "unreadable"
        print("all green" if why is None else f"not green: {why}")
        return 0 if why is None else 1
    for p in args.paths:
        print(f"{kind_of(p):8}{p}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
