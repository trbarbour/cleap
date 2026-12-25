#!/usr/bin/env python3
"""Step CAF5: the activation of the audit gate, rehearsed on temporary clones (doc/reports/REPORT-CAF5.md).

    python3 agda/caf5/rehearse.py placement      where CA11F's Program may lie, and what the inventory lacks; seconds, one use of Nix
    python3 agda/caf5/rehearse.py cases          changed copies of the migrated study, and one right copy for each kind of change
    python3 agda/caf5/rehearse.py history        which commit a change is compared with, on made-up histories
    python3 agda/caf5/rehearse.py policy         the patched CI policy refuses a weakened workflow; seconds
    python3 agda/caf5/rehearse.py full           the migrated study: the compiled program, the whole audit, CAF2 and the study's check

`--from REVISION` starts from another revision of this repository than the baseline. Nothing in the checkout changes, and
nothing here is a run of GitHub's: `history` takes the step's own script from the patched workflow and runs it in a clone
made as the workflow makes it. Exit code: 0 if everything ended as expected.
"""
from __future__ import annotations

import argparse
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Final

sys.dont_write_bytecode = True
HERE: Final = Path(__file__).resolve().parent
REPO: Final = HERE.parents[1]
BASELINE: Final = "fc3044219e04c35b14e88c5f5226a5a1c39301d9"
SAFE: Final = "--safe --cubical-compatible"
OLD: Final = "ca11f/Program.agda"
NEW: Final = "clients/CA11F/Program.agda"
MEANING: Final = "clients/CA11F/Meaning.agda"
CANONICAL: Final = "clients/CA9A/Canonical.agda"
UNEXPLAINED: Final = "and no line that this change adds in caf3/changes/ says why"
UNKNOWN: Final = "0123456789" * 4


@dataclass
class Tally:
    """Prints each outcome as it is known."""
    right: int = 0
    wrong: int = 0

    def __call__(self, ok: bool, text: str) -> None:
        self.right, self.wrong = self.right + ok, self.wrong + (not ok)
        print(("ok      " if ok else "FAILED  ") + text, flush=True)


def git(at: Path, *args: str) -> str:
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *args], cwd=at, check=True, capture_output=True, text=True).stdout


def commit(at: Path, message: str) -> str:
    git(at, "add", "-A", "-f")
    git(at, "commit", "-q", "--allow-empty", "-m", message)
    return git(at, "rev-parse", "HEAD").strip()


def clone(at: Path, revision: str) -> Path:
    subprocess.run(["git", "clone", "-q", "--no-checkout", str(REPO), str(at)], check=True)
    git(at, "checkout", "-q", "--detach", revision)
    return at


def migrate(at: Path, *steps: str) -> None:
    for step in steps:
        done = subprocess.run([sys.executable, str(HERE / "migrate.py"), str(at), step], capture_output=True, text=True)
        if done.returncode != 0:
            sys.exit(f"the migration stops at `{step}`: {done.stderr}")


@dataclass(frozen=True)
class Said:
    code: int
    findings: list[str]
    unknown: list[str]
    text: str


def heard(done: subprocess.CompletedProcess[str]) -> Said:
    of = {k: [l[len(k):].strip() for l in done.stderr.splitlines() if l.startswith(k)] for k in ("FINDING", "NO VERDICT")}
    return Said(done.returncode, of["FINDING"], of["NO VERDICT"], done.stdout + done.stderr)


def gate(at: Path, *args: str) -> Said:
    return heard(subprocess.run([sys.executable, str(at / "agda/caf3/gate.py"), *args], capture_output=True, text=True))


def load(name: str, file: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, file)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------------------------------------------------------------

def placement(revision: str, d: Path, tally: Tally) -> None:
    at = clone(d / "before", revision)
    said = gate(at, "inventory")
    stale = [f for f in said.findings if "there is no such file" in f]
    unlisted = [f.split()[0] for f in said.findings if "has no line in the inventory" in f]
    proposed = [l.split("\t") for l in subprocess.run([sys.executable, str(at / "agda/caf3/gate.py"), "propose"], check=True, capture_output=True, text=True).stdout.splitlines()]
    no_kind = [cells[1] for cells in proposed if cells[0] == "?"]
    tally(said.code == 1 and len(unlisted) + len(stale) == len(said.findings) and sorted(unlisted) == sorted(c[1] for c in proposed),
          f"gate.py inventory: exit {said.code}; {len(unlisted)} files without a line, {len(stale)} lines without a file, no other finding")
    tally(no_kind == [OLD], f"files that fit no kind: {' '.join(no_kind) or 'none'}")
    # Every other file gets its line, so that only this one is left. The migration's own step does that, after the move.
    listed = clone(d / "listed", revision)
    migrate(listed, "move", "inventory")
    line = next(l for l in (listed / "agda/caf3/inventory/CA11F.tsv").read_text().splitlines() if l.split("\t")[1:2] == [NEW])
    git(listed, "checkout", "-q", "HEAD", "--", "agda/ca11f")
    (listed / "agda" / NEW).unlink()
    file = listed / "agda/caf3/inventory/CA11F.tsv"
    complete = file.read_text()
    for kind, why in (("support-root", "an audited module lies under src/ or clients/"), ("core-root", "an audited module lies under src/ or clients/"),
                      ("driver", "and isn't --safe"), ("provisional", "a provisional module lies under src/ or clients/"), ("refused", "a refused test lies under test/refused/"),
                      ("adverse", "an adverse fixture lies under"), ("newer", "a module for another Agda lies under newer/"), ("library", "are of the kind library")):
        file.write_text(complete.replace(line, "\t".join([kind, OLD, SAFE] + ([] if kind in ("core-root", "library") else ["a trial"]))))
        said = gate(listed, "inventory")
        tally(said.code == 1 and len(said.findings) == 1 and said.findings[0].startswith(OLD) and why in said.findings[0], f"in its old place as {kind}: exit {said.code}: {' / '.join(said.findings)}")
    done = subprocess.run([str(listed / "agda/caf3/audit.sh"), OLD], stdin=subprocess.DEVNULL, capture_output=True, text=True)
    last = done.stderr.strip().splitlines()[-1]
    tally(done.returncode == 2 and not done.stdout and last == f"caf3: no evidence: no such root: {OLD}", f"the collector on the old place: exit {done.returncode}: {last}")
    moved = clone(d / "moved", revision)
    migrate(moved, "move", "inventory")
    said = gate(moved, "inventory", "--base", "HEAD")
    tally(said.code == 0 and not said.findings, f"moved, with a line for each file: exit {said.code}: {said.text.splitlines()[0]}")
    rules = [f"agda/caf3/{n}" for n in ("gate.py", "audit.sh", "src/Collect.hs", "changes")]
    tally(not git(moved, "status", "--porcelain", "--", *rules), "the gate, its accepted places, the collector and the reasons are unchanged")


# ---------------------------------------------------------------------------------------------------------------------

def cases(revision: str, d: Path, tally: Tally) -> None:
    """CAF3's frame for changed copies, on the migrated study and with the patch of this step."""
    at = clone(d / "study", revision)
    migrate(at, "move", "inventory")
    shutil.copy(HERE / "activation.patch", at / "agda/caf3/candidate.patch")
    sys.path.insert(0, str(at / "agda/caf3"))
    m = load("mutants", at / "agda/caf3/mutants.py")
    roots = (NEW, MEANING, CANONICAL)

    def imports_program(c: object) -> None:
        m.Copy.text(c, MEANING, lambda t: re.sub(r"^(open import Kics\.Base.*)$", r"\1\nimport CA11F.Program", t, count=1, flags=re.M))

    def relabel(path: str, kind: str, reason: str = "") -> Callable[[object], None]:
        return lambda c: m.Copy.line(c, path, "\t".join(filter(None, (kind, path, SAFE, reason))))

    def both(*changes: Callable[[object], None]) -> Callable[[object], None]:
        def change(c: object) -> None:
            for x in changes:
                x(c)
        return change

    def explain(path: str, before: str, after: str) -> Callable[[object], None]:
        return lambda c: m.Copy.explain(c, path, before, after, "a trial")

    def back(c: object) -> None:
        old = c.agda / OLD                                                              # type: ignore[attr-defined]
        old.parent.mkdir()
        (c.agda / NEW).rename(old)                                                      # type: ignore[attr-defined]
        m.Copy.line(c, NEW, "\t".join(("support-root", OLD, SAFE, "a trial")))
        explain(NEW, f"support-root | {SAFE}", "absent")(c)

    gone = both(lambda c: m.Copy.drop(c, CANONICAL), lambda c: m.Copy.line(c, CANONICAL, None))
    core, support, absent = f"core-root | {SAFE}", f"support-root | {SAFE}", "absent"
    strict = "CA11F.Program is core and imports "
    table = (
        m.Mutant("a valid entry, unchanged", lambda c: m.Copy.add(c, "note.txt", "nothing\n"), 0, roots=roots),
        m.Mutant("core imports the moved program", imports_program, 1, ("CA11F.Meaning is core and imports CA11F.Program, which is executable support [CA11F.Meaning -> CA11F.Program]",), roots=roots),
        m.Mutant("twin: support imports it, and Strict", m.adding({"Use": ["CA11F.Program", "CA11F.Meaning", "Agda.Builtin.Strict"]}, m.support("Use")), 0, roots=roots),
        m.Mutant("the program declared core", relabel(NEW, "core-root"), 1, (strict + "Agda.Builtin.Strict", strict + "CA10F.Program", strict + "CA10J.Program"), roots=roots),
        m.Mutant("its entry missing", lambda c: m.Copy.line(c, NEW, None), 1, (f"{NEW} is new and has no line", f"{NEW} went from '{support}' to 'absent', {UNEXPLAINED}"), roots=roots),
        m.Mutant("core reclassified as support, without a reason", relabel(MEANING, "support-root", "a trial"), 1, (f"{MEANING} went from '{core}' to '{support}', {UNEXPLAINED}",), roots=roots),
        m.Mutant("twin: with a reason", both(relabel(MEANING, "support-root", "a trial"), explain(MEANING, core, support)), 0, roots=roots),
        m.Mutant("a module deleted, without a reason", gone, 1, (f"{CANONICAL} went from '{core}' to 'absent', {UNEXPLAINED}",), roots=roots),
        m.Mutant("twin: with a reason", both(gone, explain(CANONICAL, core, absent)), 0, roots=roots),
        m.Mutant("the program put back in its old place", back, 2, (f"{OLD}: an audited module lies under src/ or clients/",), (f"no such root: {OLD}",), roots=roots),
    )
    start = d / "start"
    start.mkdir()
    m.baseline(start, roots)
    with ThreadPoolExecutor(os.cpu_count() or 1) as pool:
        for ok, text in pool.map(lambda x: m.attempt(x[1], start, d / f"case{x[0]}"), enumerate(table)):
            tally(ok, text[8:].rstrip())


# ---------------------------------------------------------------------------------------------------------------------
# Which commit is the change compared with? Each history starts from a small part of the study with the gate switched on.

@dataclass(frozen=True)
class History:
    name: str
    event: str
    before: str                         # what GitHub would give as `github.event.before`: a commit, or a word for none
    head: str
    first_parent: int                   # the exit code with CAF3's patch, which compares with HEAD^1
    whole: int                          # and with this step's patch
    depth: int = 2


def script_of(workflow: str) -> tuple[str, dict[str, str]]:
    """The last step of the job `agda`, for the part `roots`: its script and its plain variables."""
    job = workflow.split("\n  agda:\n", 1)[1].split("\n  # Checks that read only", 1)[0]
    step = job.split("- name: Check the study", 1)[1]
    given = dict(re.findall(r"^          ([A-Z_]+): (.*)$", step.split("run:", 1)[0], re.M))
    run = step.split("        run: ", 1)[1]
    script = "\n".join(l[10:] for l in run.splitlines()[1:]) if run.startswith("|") else run
    return script.replace("${{ matrix.part }}", "roots"), given


def as_ci(origin: Path, h: History, at: Path) -> Said:
    """The job's step in a shallow clone of the commit that the event is about."""
    at.mkdir()
    git(at, "init", "-q")
    git(at, "remote", "add", "origin", f"file://{origin}")
    git(at, "fetch", "-q", "--no-tags", f"--depth={h.depth}", "origin", h.head)
    git(at, "checkout", "-q", "--detach", "FETCH_HEAD")
    script, given = script_of((at / ".github/workflows/ci.yml").read_text())
    values = {"${{ github.event_name }}": h.event, "${{ github.event.before }}": h.before}
    if any("${{" in v and v not in values for v in given.values()) or "${{" in script:
        raise ValueError("the step uses something else of GitHub's")
    env = os.environ | {k: values.get(v, v) for k, v in given.items()}
    return heard(subprocess.run(["bash", "-e", "-c", script], cwd=at, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True))


def history(revision: str, d: Path, tally: Tally) -> None:
    at = clone(d / "study", revision)
    migrate(at, "move", "inventory")
    candidate = at / "agda/caf3/candidate.patch"
    sys.path.insert(0, str(at / "agda/caf3"))
    m = load("mutants", at / "agda/caf3/mutants.py")
    said: dict[tuple[str, str], Said] = {}
    names: Sequence[History] = ()
    for patch in ("first parent", "whole change"):
        if patch == "whole change":
            shutil.copy(HERE / "activation.patch", candidate)
        o = d / f"origin {patch.split()[0]}"
        o.mkdir()
        m.baseline(o, m.SMALL)
        git(o, "config", "uploadpack.allowAnySHA1InWant", "true")       # as GitHub does
        git(o, "branch", "-M", "main")
        copy = m.Copy(o / "agda")
        start = git(o, "rev-parse", "HEAD").strip()

        def grown(*changes: Callable[[], object], base: str = start) -> str:
            """Commits on a commit, one for each change; the last commit."""
            git(o, "checkout", "-q", "--detach", base)
            for change in changes:
                change()
                commit(o, "a change")
            return git(o, "rev-parse", "HEAD").strip()

        def note() -> None:
            (o / "doc").mkdir(exist_ok=True)
            with (o / "doc/note.md").open("a") as f:
                f.write("a note\n")

        def removed() -> None:
            """A root goes with its line, and what it alone reached becomes a root. No reason is given."""
            m.dropped(copy)
            copy.line(m.CHOICE, f"core-root\t{m.CHOICE}\t{SAFE}")

        def restored() -> None:
            git(o, "checkout", "-q", start, "--", "agda")

        def merged(branch: str, base: str) -> str:
            git(o, "checkout", "-q", "--detach", base)
            git(o, "merge", "-q", "--no-ff", "-m", "a merge", branch)
            return git(o, "rev-parse", "HEAD").strip()

        early = grown(removed, note)
        explained = grown(lambda: m.retired(copy), note)
        ahead = grown(note)
        side = grown(removed, lambda: (o / "agda/note.txt").write_text("a note\n"))
        test_merge = merged(side, ahead)
        names = (
            History("push of two commits: the first removes an entry, the last changes a document", "push", start, early, 0, 1),
            History("the same in one commit", "push", start, grown(removed), 1, 1),
            History("twin: the first commit gives a reason", "push", start, explained, 0, 0),
            History("push of two commits: the second puts back what the first removes", "push", start, grown(removed, restored), 1, 0),
            History("pull request of two such commits, as GitHub's test merge", "pull_request", "", test_merge, 1, 1),
            History("push of the merge of that pull request", "push", ahead, test_merge, 1, 1),
            History("push after which the earlier commit is on no branch", "push", grown(note, note), early, 0, 1),
            History("push whose earlier commit can't be had", "push", UNKNOWN, early, 0, 2),
            History("push that names no earlier commit", "push", "", early, 0, 2),
            History("push of a new branch", "push", "0" * 40, early, 0, 2),
            History("a pull request's test merge without its parents", "pull_request", "", test_merge, 2, 2, depth=1),
        )
        with ThreadPoolExecutor(os.cpu_count() or 1) as pool:
            for h, x in zip(names, pool.map(lambda p: as_ci(o, p[1], d / f"{patch.split()[0]} run {p[0]}"), enumerate(names))):
                said[patch, h.name] = x
        if patch == "whole change":
            routed = d / "routed"
            subprocess.run(["git", "-c", "advice.detachedHead=false", "clone", "-q", str(o), str(routed)], check=True)
            git(routed, "checkout", "-q", "--detach", early)
            out = subprocess.run([sys.executable, "scripts/change_routes.py", "changes", "--event", "push", "--before", start], cwd=routed, check=True, capture_output=True, text=True).stdout.split()
            tally("agda=true" in out, f"a push of two commits whose last changes a document still runs the Agda job: {' '.join(out)}")
            # Recovery: whoever has the whole history names the last commit that was checked.
            done = heard(subprocess.run(["agda/scripts/check.sh", "roots"], cwd=routed, env=os.environ | {"CLEAP_AGDA_BASE": start}, stdin=subprocess.DEVNULL, capture_output=True, text=True))
            tally(done.code == 1 and len(done.findings) == 1 and UNEXPLAINED in done.findings[0], f"recovery with a full clone and the commit named: exit {done.code}: {' / '.join(done.findings)}")
    for h in names:
        a, b = said["first parent", h.name], said["whole change", h.name]
        ok = (a.code, b.code) == (h.first_parent, h.whole) and all((x.code == 2) == bool(x.unknown) and (x.code != 1 or [UNEXPLAINED in f for f in x.findings] == [True]) for x in (a, b))
        tally(ok, f"{h.name}: HEAD^1 gives {a.code}, the whole change {b.code}" + "".join(f"\n          {f}" for f in b.findings + b.unknown) + ("" if ok else a.text + b.text))


# ---------------------------------------------------------------------------------------------------------------------

def policy(revision: str, d: Path, tally: Tally) -> None:
    """The patched self-test of scripts/change_routes.py must refuse a workflow that is weakened."""
    at = clone(d / "patched", revision)
    migrate(at, "activate")
    ci = at / ".github/workflows/ci.yml"
    text = ci.read_text()
    agda = text.index("\n  agda:\n")

    def accepted() -> bool:
        return subprocess.run([sys.executable, "scripts/change_routes.py", "--self-test"], cwd=at, capture_output=True).returncode == 0

    tally(accepted(), "the patched policy passes its self-test")
    for what, old, new in (("the matrix without `roots`", "routes, roots]", "routes]"),
                           ("a push compared with HEAD^1 again", "            base=$BEFORE\n", ""),
                           ("the event's earlier commit not given", "          BEFORE: ${{ github.event.before }}\n", ""),
                           ("the base not passed on", "          CLEAP_AGDA_BASE=$base ./agda", "          ./agda"),
                           ("another commit checked out than the test merge", "          fetch-depth: 2\n", "          fetch-depth: 2\n          ref: main\n"),
                           ("a checkout without the first parent", "          fetch-depth: 2\n", ""),
                           ("a step that can be skipped", "        env:\n          EVENT", "        if: github.event_name == 'push'\n        env:\n          EVENT")):
        if text.count(old, agda) != 1:
            sys.exit(f"{what}: {old!r} is there {text.count(old, agda)} times")
        ci.write_text(text[:agda] + text[agda:].replace(old, new))
        tally(not accepted(), f"refused: {what}")


# ---------------------------------------------------------------------------------------------------------------------

def full(revision: str, d: Path, tally: Tally) -> None:
    at = clone(d / "study", revision)
    migrate(at, "move", "inventory")
    commit(at, "the move and the inventory")
    roots = [l for l in (at / "agda/ca11f/roots.txt").read_text().splitlines() if l and not l.startswith("#")]
    for what, command in (("the compiled program", ["nix-shell", "agda/toolchain.nix", "--run", "python3 agda/ca11f/resume.py check && python3 agda/ca11f/resume.py support"]),
                          ("the audit", [sys.executable, "agda/caf3/gate.py", "check", "--base", "HEAD^1"]),
                          ("CAF2 on the core roots of CA11F", ["agda/caf2/run.sh", "roots", *roots]),
                          ("the study's check", ["agda/scripts/check.sh"])):
        done = subprocess.run(command, cwd=at, stdin=subprocess.DEVNULL, capture_output=True, text=True)
        tally(done.returncode == 0, f"{what}: exit {done.returncode}\n" + "\n".join("          " + l for l in (done.stdout + done.stderr).splitlines()[-12:]))


PARTS: Final = {"placement": placement, "cases": cases, "history": history, "policy": policy, "full": full}


def main() -> int:
    ap = argparse.ArgumentParser(prog="rehearse.py")
    ap.add_argument("part", choices=PARTS)
    ap.add_argument("--from", dest="revision", default=BASELINE)
    args = ap.parse_args()
    tally = Tally()
    with tempfile.TemporaryDirectory() as d:
        PARTS[args.part](args.revision, Path(d), tally)
    print(f"{args.part}: {tally.right} of {tally.right + tally.wrong} as expected")
    return 1 if tally.wrong else 0


if __name__ == "__main__":
    sys.exit(main())
