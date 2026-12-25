#!/usr/bin/env python3
"""Step I33: planted fixtures, the rule of rule.patch, and what a build from nothing really compiles.

    scripts/i33/trial.py TREE [CASE...]      Markdown. TREE: a **disposable** clone that holds the baseline. It is changed, and its build directory deleted

For each case: the baseline with rule.patch and the planted files; `lake exe inventory`; then `.lake/build` is deleted and `lake build --wfail`
makes everything again, so that no compiled module is left from before; the compiled modules are compared with the census of step I30, which
reads the import graph. Then the fixture is given a check that must fail, and the build runs once more: it fails exactly if the fixture is
elaborated. Lake's artifact cache (LAKE_CACHE_DIR, as in CI) spares the compiling of what didn't change; what it restores is what was asked for.
Needs Lean 4.36.0 on the PATH. Exit 1 if a case comes out otherwise than written down here.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import variants as vs      # noqa: E402
sys.path.insert(0, str(HERE.parent / "i30"))
import census as cs        # noqa: E402

MODULE: Final = "Cleap.Tests.I33New"
NEW: Final = "Cleap/Tests/I33New.lean"
PASSING, FAILING = "import Cleap.Category\n#guard true\n", "import Cleap.Category\n#guard false\n"
HAND, TESTS, LAKE = "Audit/Inventory.lean", "CleapTests.lean", "lakefile.toml"
BY_TEST, BY_BRIDGE = "Cleap/Tests/AuditCycle.lean", "Cleap/Bridge/E12Numeral.lean"
SCRIPT: Final = "scripts/checks.d/990-I33-planted.sh"
LIBRARY: Final = f'\n[[lean_lib]]\nname = "I33Root"\nroots = ["{MODULE}"]\n'
Edit = tuple[str, str, str]                      # (file, text that occurs once in it, what stands there instead)
IMPORT: Final = f"import {MODULE}\n"


LAST: Final = 'it breaks the rule that it tests")\n'          # the end of `uncompiledFixtures`, which is sorted


def apart(reason: str) -> Edit:
    return (HAND, LAST, LAST[:-1] + f',\n    (`{MODULE}, "{reason}")\n')


def importing(path: str) -> Edit:
    """An import before the file's first one."""
    first = {TESTS: "import Cleap.Tests.Audit\n", BY_TEST: "import Cleap.Meta.AuditChecks\n", BY_BRIDGE: "import Cleap.Std.Ground\n"}[path]
    return (path, first, IMPORT + first)


@dataclass(frozen=True)
class Case:
    what: str
    edits: tuple[Edit, ...]
    reported: bool                               # the rule speaks
    built: bool                                  # `lake build` elaborates the fixture
    files: dict[str, str] = field(default_factory=dict)
    script: bool | None = None                   # the planted script notices the failing check

    @property
    def excepted(self) -> bool:
        """It is about `uncompiledFixtures`, which variants.py doesn't read."""
        return any(old == LAST for _, old, _ in self.edits)


CASES: Final[dict[str, Case]] = {
    "disconnected": Case("Disconnected: listed, imported by nothing", (), True, False),
    "comment": Case("The import is there, inside a comment", ((TESTS, "import Cleap.Tests.Audit\n", f"/- {IMPORT}-/\nimport Cleap.Tests.Audit\n"),), True, False),
    "direct": Case("`CleapTests.lean` imports it", (importing(TESTS),), False, True),
    "indirect": Case("Indirect: a test that `CleapTests.lean` imports does", (importing(BY_TEST),), False, True),
    "bridge": Case("Indirect: only a module of `Cleap.Bridge` does, which `CleapTests` doesn't reach", (importing(BY_BRIDGE),), False, True),
    "root": Case("Build-only root: a new default library has it as its root", ((LAKE, '"KicsLean", "bench",', '"KicsLean", "I33Root", "bench",'),), True, True, {LAKE: LIBRARY}),
    "root-unused": Case("The same library, but no default target", (), True, False, {LAKE: LIBRARY}),
    "script-runs": Case("Script only: a self-test of CI has Lean elaborate the file", (), True, False, {SCRIPT: f"# group: a\nset -e\nlake env lean {NEW}\n"}, True),
    "script-reads": Case("Script only: a self-test of CI reads the file as text", (), True, False, {SCRIPT: f"# group: a\nset -e\ngrep -q guard {NEW}\n"}, False),
    "separate": Case("The same, with its reason in `uncompiledFixtures`", (apart("read as text by a self-test"),), False, False, {SCRIPT: f"# group: a\nset -e\ngrep -q guard {NEW}\n"}, False),
    "no-reason": Case("In `uncompiledFixtures`, without a reason", (apart(""),), True, False),
    "outdated": Case("In `uncompiledFixtures`, but imported now", (apart("why"), importing(TESTS)), True, True),
    "head-lost": Case("`CleapTests.lean` imports it, but `CleapTests` is no default target any more", (importing(TESTS), (LAKE, '"Cleap", "CleapTests",', '"Cleap",')), False, False),
}


def run(tree: Path, *command: str) -> tuple[int, str]:
    r = subprocess.run(command, cwd=tree, capture_output=True, text=True, check=False)
    return r.returncode, r.stdout + r.stderr


def must(tree: Path, *command: str) -> str:
    code, said = run(tree, *command)
    assert code == 0, f"{' '.join(command)}: exit {code}\n{said[-2500:]}"
    return said


def files_of(case: Case, read: Callable[[str], str]) -> dict[str, str]:
    """The files that the case changes or adds, as they are then."""
    listed: Edit = (HAND, "    (`Cleap.Tests.P17Fault,", f"    (`{MODULE}, \"planted\"),\n    (`Cleap.Tests.P17Fault,")
    out = {NEW: PASSING}
    for path, old, new in (listed, *case.edits):
        text = out[path] if path in out else read(path)
        assert text.count(old) == 1, (path, old)
        out[path] = text.replace(old, new)
    for path, more in case.files.items():
        out[path] = (out[path] if path in out else "" if path == SCRIPT else read(path)) + more
    return out


def plant(tree: Path, case: Case) -> None:
    must(tree, "git", "checkout", "-q", "-f", "--detach", vs.BASELINE)
    must(tree, "git", "clean", "-qfd")
    must(tree, "git", "apply", str(HERE / "rule.patch"))
    for path, text in files_of(case, lambda q: (tree / q).read_text()).items():
        (tree / path).write_text(text)
    must(tree, "git", "add", "-A")
    must(tree, "git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", "planted")


def trial(tree: Path, case: Case) -> tuple[str, bool]:
    t = time.perf_counter()
    plant(tree, case)
    must(tree, "lake", "build", "inventory")
    code, said = run(tree, "lake", "-q", "exe", "inventory")
    rule = [l for l in said.splitlines() if "I33:" in l]
    assert code == int(bool(rule)), said
    assert all(MODULE in l for l in rule), rule
    v = vs.view(cs.read_tree(str(tree), "HEAD"))
    if not case.excepted:
        assert (NEW in vs.judge(v)["heads"].reported) == bool(rule), "variants.py and rule.patch disagree"
    shutil.rmtree(tree / ".lake/build")
    must(tree, "lake", "build", "--wfail")
    there = cs.compiled(tree / ".lake/build/lib/lean")
    same = there == v.default
    code, _ = run(tree, sys.executable, str(HERE.parent / "i30/census.py"), "HEAD")
    assert code in (0, 1)
    (tree / NEW).write_text(FAILING)
    code, said = run(tree, "lake", "build", "--wfail")
    elaborated = code != 0
    assert not elaborated or "I33New.lean:2:0" in said, said[-1500:]
    noticed = None
    if case.script is not None:
        noticed = run(tree, "bash", SCRIPT)[0] != 0
    others = ""
    if case.what == CASES["head-lost"].what:
        (tree / NEW).write_text(PASSING)
        code, said = run(tree, "lake", "exe", "coverage")
        others = "; `lake exe coverage`: " + ("passes" if code == 0 else next(l for l in said.splitlines() if "H6" in l))
    good = bool(rule) == case.reported and elaborated == case.built == (NEW in there) and same and noticed == case.script
    verdict = "right" if bool(rule) != (elaborated or case.what == CASES["separate"].what) else "**speaks without need**" if rule and elaborated else "**silent**" if not rule else "right"
    if case.what == CASES["outdated"].what:
        verdict = "right: the entry is outdated"
    if noticed:
        verdict = "**needs a reason**: a script elaborates it"
    return (f"| {case.what} | {'reports it' if rule else 'nothing'} | {'yes' if elaborated else 'no'} | {len(there)}, {'the same' if same else '**others**'} | {verdict}{others} | "
            f"{time.perf_counter() - t:.0f} |" + ("" if good else " **otherwise than expected**")), good


def main() -> int:
    tree = Path(sys.argv[1]).resolve()
    assert not tree.samefile(HERE.parents[1]), "not on the checkout that this runs from"
    assert "LAKE_CACHE_DIR" in os.environ and os.environ.get("LAKE_ARTIFACT_CACHE") == "true", "set Lake's cache, or each case takes 25 minutes"
    good = True
    print("| Planted | The rule | Elaborated by `lake build` | Compiled modules, against the census | Verdict on the rule | Seconds |\n|---|---|---|---|---|---:|", flush=True)
    for name, case in CASES.items():
        if len(sys.argv) > 2 and name not in sys.argv[2:]:
            continue
        line, ok = trial(tree, case)
        good &= ok
        print(line, flush=True)
    return int(not good)


if __name__ == "__main__":
    sys.exit(main())
