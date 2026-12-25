#!/usr/bin/env python3
"""Step I30: a test that must fail (`#guard false`) is planted and left out in several ways. Which of the repository's own checks says so?

    scripts/i30/trial.py TREE everything [TEXT]    the forgotten fixture against each other script that CI's Lean jobs run on a change, or those with TEXT in their name
    scripts/i30/trial.py TREE [CASE...]      Markdown; TREE: a **disposable** clone at the baseline, built with `lake build`. It is changed

Needs Lean 4.36.0 on the PATH. Each case starts from the baseline's files. The exit is 1 if a case comes out otherwise than EXPECTED says.
"""
from __future__ import annotations

import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census as cs     # noqa: E402
from test_census import BASELINE, HAND, NEW, TESTS, Files, World, entered, fixture, git     # noqa: E402

FAILING: Final = "import Cleap.Category\n#guard false\n"
ENTRY: Final = "Audit/examples/Cleap.Tests.I30New.entry"
CHECKS: Final = {"build": ("lake", "build", "--wfail"), "inventory": ("lake", "exe", "inventory"), "lake test": ("lake", "test"), "coverage": ("lake", "exe", "coverage")}


@dataclass(frozen=True)
class Case:
    what: str
    files: Files
    write: bool                                  # the author ran `lake exe inventory --write`, as the rules ask
    olean: bool                                  # a compiled module is left from an earlier, harmless version of the file
    fails: frozenset[str]                        # the checks that must notice; the census has its own column


def cases(w: World) -> dict[str, Case]:
    apart = entered(w.read(HAND), "separateModules", "Cleap.Tests.I30New")
    listed: Files = {NEW: FAILING, HAND: fixture(w, "Cleap.Tests.I30New")}
    return {
        "unlisted": Case("In no list at all", {NEW: FAILING}, True, False, frozenset({"inventory"})),
        "example-unwritten": Case("An example with its entry file; the generated lists not written again", {NEW: FAILING, ENTRY: "synthetic\n"}, False, False, frozenset({"inventory"})),
        "example": Case("The same, with the lists written: the audit's imports have it", {NEW: FAILING, ENTRY: "synthetic\n"}, True, False, frozenset({"build"})),
        "apart": Case("An example listed as loaded on its own", {NEW: FAILING, ENTRY: "synthetic\n", HAND: apart}, True, False, frozenset({"coverage"})),
        "apart-stale": Case("The same, with a compiled module left from before", {NEW: FAILING, ENTRY: "synthetic\n", HAND: apart}, True, True, frozenset()),
        "fixture": Case("**A fixture that `CleapTests.lean` doesn't import**", listed, True, False, frozenset()),
        "fixture-imported": Case("The same with the import", {**listed, TESTS: w.read(TESTS) + "import Cleap.Tests.I30New\n"}, True, False, frozenset({"build"})),
    }


def run(tree: str, *command: str) -> tuple[int, str]:
    r = subprocess.run(command, cwd=tree, capture_output=True, text=True, check=False)
    return r.returncode, r.stdout + r.stderr


def everything(w: World, some: str) -> int:
    """The gap once more: the other steps of `.github/workflows/ci.yml` for Lean, each with the forgotten fixture in place. Exit 1 if one of them notices."""
    git(w.path, "checkout", "-q", "--detach", BASELINE)
    Path(w.path, ".lake/build/lib/lean", NEW).with_suffix(".olean").unlink(missing_ok=True)
    w.commit(cases(w)["fixture"].files)
    code, said = run(w.path, "lake", "exe", "inventory", "--write")
    assert code == 0, said
    noticed = False
    texts = ("check-owner-imports", "check-source-deps", "check-forbidden", "check-guard-order", "check-classical", "check-compat", "check-trace")
    commands = [["lake", "build", "--wfail"], *([f"scripts/{t}.sh"] for t in texts)]
    commands += [["bash", str(f.relative_to(w.path))] for f in sorted(Path(w.path, "scripts/checks.d").iterdir())]
    for command in commands:
        if some not in " ".join(command):
            continue
        t = time.perf_counter()
        code, said = run(w.path, *command)
        noticed |= code != 0
        print(f"{' '.join(command)}: exit {code}, {time.perf_counter() - t:.0f} s" + (f"\n{said[-1500:]}" if code else ""), flush=True)
    git(w.path, "checkout", "-q", "-f", "--detach", BASELINE)
    return int(noticed)


def main() -> int:
    tree, *names = sys.argv[1:]
    assert not Path(tree).resolve().samefile(Path(__file__).resolve().parents[2]), "not on the checkout that this runs from"
    w = World(tree)
    if names[:1] == ["everything"]:
        return everything(w, "".join(names[1:]))
    good = True
    print("| Case | " + " | ".join(CHECKS) + " | census | Seconds |\n|---|" + "---|" * (len(CHECKS) + 2), flush=True)
    for name, case in cases(w).items():
        if names and name not in names:
            continue
        t = time.perf_counter()
        git(tree, "checkout", "-q", "--detach", BASELINE)
        olean = Path(tree, ".lake/build/lib/lean", NEW).with_suffix(".olean")
        olean.unlink(missing_ok=True)
        w.commit(case.files)
        if case.write:
            run(tree, "lake", "exe", "inventory", "--write")
            if TESTS in case.files:
                run(tree, sys.executable, "scripts/gen-e3-company.py")
        if case.olean:
            source = Path(tree, NEW)
            source.write_text(FAILING.replace("#guard false", "#guard true"))
            code, said = run(tree, "lake", "env", "lean", "-o", str(olean), NEW)
            assert code == 0, said
            source.write_text(FAILING)
        git(tree, "add", "-A")
        git(tree, "commit", "-q", "--allow-empty", "-m", "as written")
        census = w.look("HEAD").findings()
        cells = []
        failed = set()
        for check, command in CHECKS.items():
            if "build" in failed:                # the others need a finished build, and CI doesn't start them
                cells.append("not run")
                continue
            code, said = run(tree, *command)
            lines = [l.strip() for l in said.splitlines() if l.strip() and "LEAN_PATH=" not in l]
            why = next((l for l in lines if l.startswith("error:")), lines[-1]) if code else ""
            if code:
                failed.add(check)
            cells.append(f"**fails**: {why[:200].replace('|', '/').replace(f'{tree}/', '')}" if code else "passes")
        good &= failed == case.fails
        print(f"| {case.what} | " + " | ".join(cells) + f" | {', '.join(census.values()) or 'none'} | {time.perf_counter() - t:.0f} |" + ("" if failed == case.fails else " **otherwise than expected**"), flush=True)
    git(tree, "checkout", "-q", "--detach", BASELINE)
    return int(not good)


if __name__ == "__main__":
    sys.exit(main())
