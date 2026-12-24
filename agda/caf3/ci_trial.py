#!/usr/bin/env python3
"""Step CAF3: the proposed CI changes (candidate.patch) tried on a clone, without running Agda.

    python3 agda/caf3/ci_trial.py

The patched policy must pass its own self-test, and that test must refuse each weakened form of the workflow. Then the
verdict of `all green` is asked about each way in which the job `agda` can end, for a change to the study and for one to
documents alone. That each exit code of the gate fails the job is tried by mutants.py, which runs the job itself.
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final, NoReturn

REPO: Final = Path(__file__).resolve().parents[2]
CI: Final = ".github/workflows/ci.yml"
CHECK: Final = "agda/scripts/check.sh"
ROUTES: Final = "scripts/change_routes.py"

# What is weakened, and the text that is replaced once.
WEAKER: Final[tuple[tuple[str, str, str, str], ...]] = (
    ("the matrix without the part", CI, "routes, roots]", "routes]"),
    ("the check without the part", CHECK, "collision routes roots)", "collision routes)"),
    ("both without the part", "", "", ""),
    ("a step that can be skipped", CI, "      - name: Check the study (${{ matrix.part }})\n", "      - name: Check the study (${{ matrix.part }})\n        if: matrix.part != 'roots'\n"),
    ("a part excluded from the matrix", CI, "routes, roots]\n", "routes, roots]\n        exclude: [{part: roots}]\n"),
    ("a failure that is overlooked", CI, "    strategy:\n      fail-fast: false\n      matrix:\n        part: [modules", "    continue-on-error: true\n    strategy:\n      fail-fast: false\n      matrix:\n        part: [modules"),
    ("a checkout without the base", CI, "          fetch-depth: 2\n      - name: Install Nix", "      - name: Install Nix"),
    ("no base to compare with", CI, "          CLEAP_AGDA_BASE: HEAD^1\n", "          OTHER: HEAD^1\n"),
)


def fail(message: str) -> NoReturn:
    sys.exit(f"ci trial: {message}")


def self_test(at: Path) -> bool:
    return subprocess.run([sys.executable, str(at / ROUTES), "--self-test"], cwd=at, capture_output=True, text=True).returncode == 0


def swap(at: Path, file: str, old: str, new: str) -> None:
    text = (at / file).read_text()
    if text.count(old) != 1:
        fail(f"{file} has {text.count(old)} times {old!r}")
    (at / file).write_text(text.replace(old, new))


def commit(at: Path) -> None:
    git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
    subprocess.run([*git, "add", "-A"], cwd=at, check=True)
    subprocess.run([*git, "commit", "-qm", "x"], cwd=at, check=True)


def suites(at: Path, paths: list[str]) -> dict[str, str]:
    """What the policy selects for a commit that changes these files."""
    for path in paths:
        (at / path).parent.mkdir(parents=True, exist_ok=True)
        with (at / path).open("a") as f:
            f.write("\n")
    commit(at)
    done = subprocess.run([sys.executable, str(at / ROUTES), "changes", "--event", "pull_request", "--before", ""], cwd=at, capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the policy fails on {paths}: {done.stderr}")
    return dict(line.split("=", 1) for line in done.stdout.splitlines() if "=" in line)


def green(at: Path, outputs: dict[str, str], agda: str | None) -> bool:
    lean = "success" if outputs["lean"] == "true" else "skipped"
    needs: dict[str, object] = {j: {"result": lean, "outputs": {}} for j in ("build", "audit", "imports", "self-test")}
    needs |= {"scripts": {"result": "success", "outputs": {}}, "changes": {"result": "success", "outputs": outputs}}
    if agda is not None:
        needs["agda"] = {"result": agda, "outputs": {}}
    return subprocess.run([sys.executable, str(at / ROUTES), "verdict"], env=os.environ | {"NEEDS": json.dumps(needs)}, capture_output=True).returncode == 0


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        at = Path(name) / "clone"
        subprocess.run(["git", "clone", "-q", "--no-hardlinks", str(REPO), str(at)], check=True)
        subprocess.run(["git", "apply", str(REPO / "agda/caf3/candidate.patch")], cwd=at, check=True)
        if not self_test(at):
            fail("the patched policy fails its own self-test")
        print("ok      the patched policy passes its self-test")
        for what, file, old, new in WEAKER:
            before = {p: (at / p).read_text() for p in (CI, CHECK)}
            if file:
                swap(at, file, old, new)
            else:
                swap(at, CI, "routes, roots]", "routes]")
                swap(at, CHECK, "collision routes roots)", "collision routes)")
            if self_test(at):
                fail(f"the self-test accepts {what}")
            for p, text in before.items():
                (at / p).write_text(text)
            print(f"ok      refused: {what}")
        commit(at)
        for what, paths, wanted in (("a change to the study", ["agda/src/Kics/Base.agda"], "success"),
                                    ("a change to the inventory", ["agda/caf3/inventory/CA11A.tsv"], "success"),
                                    ("a change to documents alone", ["doc/trace/CAF3.md"], "skipped")):
            outputs = suites(at, paths)
            for end in ("success", "failure", "cancelled", "skipped", None):
                if green(at, outputs, end) != (end == wanted):
                    fail(f"{what}, job agda {end}: the verdict is wrong")
            print(f"ok      {what}: agda={outputs['agda']} lean={outputs['lean']}; green only if the job ends with {wanted}, and not if it is missing")


if __name__ == "__main__":
    main()
