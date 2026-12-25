#!/usr/bin/env python3
"""Tests of census.py. **Every change here is made up**, on a disposable clone of the baseline. No network, no Lean. Usage, in a clone:

    scripts/i30/test_census.py      one line for each test; exit 1 at a failure
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import traceback
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census as cs     # noqa: E402
from census import Census, Change, Unknown     # noqa: E402

ROOT: Final = Path(__file__).resolve().parents[2]
BASELINE: Final = "fc3044219e04c35b14e88c5f5226a5a1c39301d9"
Files = dict[str, str | None]
TESTS, HAND, AUDIT = "CleapTests.lean", "Audit/Inventory.lean", "Cleap/Bridge/AuditAllImports.lean"
NEW: Final = "Cleap/Tests/I30New.lean"


def git(cwd: str, *args: str) -> str:
    env = {**os.environ, **{f"GIT_{r}_{k}": v for r in ("AUTHOR", "COMMITTER") for k, v in (("NAME", "t"), ("EMAIL", "t@example.invalid"), ("DATE", "2026-12-24T00:00:00Z"))}}
    return subprocess.run(["git", *args], cwd=cwd, env=env, check=True, capture_output=True, text=True).stdout.strip()


@dataclass
class World:
    path: str
    known: dict[str, str] = field(default_factory=dict)

    def read(self, path: str, rev: str = BASELINE) -> str:
        return git(self.path, "show", f"{rev}:{path}") + "\n"

    def commit(self, files: Files, parent: str = BASELINE) -> str:
        git(self.path, "checkout", "-q", "--detach", parent)
        for p, text in files.items():
            f = Path(self.path, p)
            if text is None:
                f.unlink()
            else:
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text)
        git(self.path, "add", "-A")
        git(self.path, "commit", "-q", "-m", "synthetic")
        return git(self.path, "rev-parse", "HEAD")

    def look(self, rev: str) -> Census:
        return cs.census(cs.read_tree(self.path, rev, self.known))

    def change(self, base: str, head: str) -> Change:
        return cs.compare(self.look(base), self.look(head), cs.renames(self.path, base, head))


def row(c: Census, path: str) -> cs.Row:
    return next(r for r in c.rows if r.path == path)


def once(text: str, old: str, new: str) -> str:
    assert text.count(old) == 1, old
    return text.replace(old, new)


def entered(text: str, of: str, module: str) -> str:
    """The hand list `of` with one more module, where its order wants it (`Audit.InventoryTests` checks the order)."""
    lines = text.splitlines(keepends=True)
    start = lines.index(f"def {of} : List Entry := [\n") + 1
    at = next(i for i in range(start, len(lines)) if lines[i].lstrip(" (`").split(",")[0] > module)
    assert lines[at].startswith("    (`"), "no entry after it"
    return "".join([*lines[:at], f"    (`{module}, \"synthetic\"),\n", *lines[at:]])


def fixture(w: World, module: str) -> str:
    return entered(w.read(HAND), "fixtureModules", module)


def unknown(act: Callable[[], object], text: str) -> None:
    try:
        act()
    except Unknown as e:
        assert text in str(e), e
        return
    raise AssertionError(f"no Unknown: {text}")


FORGOTTEN: Final = "import Cleap.Category\n#guard false\n"


# ---------------------------------------------------------------------------------------------------------------

def test_baseline(w: World) -> None:
    """No finding, and each kind of file as somebody who knows it would say."""
    c = w.look(BASELINE)
    assert not c.findings() and len(c.rows) == 950
    for path, build, role, direct in (
            ("CleapTests.lean", "default", "test root", True), ("Cleap/Tests/Audit.lean", "default", "example", True),
            ("Cleap/Tests/E13Base.lean", "default", "fixture", False), ("Cleap/Tests/I14Narrow.lean", "default", "example", False),
            ("Cleap/Bridge/E3CompanyV5.lean", "default", "generated", True), ("AuditFixtures/Bad.lean", "explicit", "fixture", False),
            ("AuditFixtures/ClassicalText.lean", "script", "fixture", False), ("scripts/m17/Measure.lean", "package", "script", True),
            ("scripts/m17/Replay.lean", "document", "script", False), ("scripts/second-kernel/ExportCheck.lean", "explicit", "script", True)):
        r = row(c, path)
        assert (r.build, r.role, r.direct) == (build, role, direct), r
    # The three questions are separate: built and not loaded, built and loaded and not audited, audited.
    assert not row(c, "Bench.lean").in_audit and row(c, "Cleap/Tests/E5RogueInstance.lean").loaded and not row(c, "Cleap/Tests/E5RogueInstance.lean").in_audit
    assert not row(c, "CleapCompat/With.lean").loaded and row(c, "CleapCompat/With.lean").build == "default"
    assert row(c, "Cleap/Tests/Audit.lean").in_audit


def test_forgotten(w: World) -> None:
    """A fixture that `CleapTests.lean` doesn't import: an omission. With the import: none."""
    files: Files = {NEW: FORGOTTEN, HAND: fixture(w, "Cleap.Tests.I30New")}
    head = w.commit(files)
    r = row(w.look(head), NEW)
    assert (r.finding, r.build, r.role) == ("OMISSION", "NONE", "fixture"), r
    assert w.change(BASELINE, head) == Change((), (), (NEW,), ())
    whole = w.commit({**files, TESTS: w.read(TESTS) + "import Cleap.Tests.I30New\n"})
    # An import after the first comment is still a header only if nothing else stands before it, as in this root.
    assert row(w.look(whole), NEW).build == "default" and not w.look(whole).findings()


def test_forgotten_example(w: World) -> None:
    """An example that `CleapTests.lean` doesn't import is built all the same once the generated lists are written, by the audit's imports."""
    entry: Files = {NEW: FORGOTTEN, "Audit/examples/Cleap.Tests.I30New.entry": "synthetic\n"}
    assert row(w.look(w.commit(entry)), NEW).finding == "OMISSION"
    r = row(w.look(w.commit({**entry, AUDIT: w.read(AUDIT) + "import Cleap.Tests.I30New\n"})), NEW)
    assert r.finding is None and r.by == ("CleapBridge",) and r.in_audit, r


def test_transitive(w: World) -> None:
    """Reached through a test that is imported, at two steps."""
    leaf, middle = NEW, "Cleap/Tests/I30Middle.lean"
    head = w.commit({leaf: FORGOTTEN, middle: "import Cleap.Tests.I30New\n", TESTS: w.read(TESTS) + "import Cleap.Tests.I30Middle\n"})
    c = w.look(head)
    assert not c.findings() and not row(c, leaf).direct and row(c, middle).direct and row(c, leaf).by == ("CleapTests",)
    without = w.look(w.commit({leaf: FORGOTTEN, middle: "import Cleap.Tests.I30New\n"}))
    assert without.findings() == {leaf: "OMISSION", middle: "OMISSION"}


def test_commented(w: World) -> None:
    """An import in a comment of either kind is none, and one on the same line after a comment is one."""
    base = w.commit({NEW: FORGOTTEN})
    for text, finding in (("-- import Cleap.Tests.I30New\n", True), ("/- import\nimport Cleap.Tests.I30New\n-/\n", True), ("/- x -/ import Cleap.Tests.I30New\n", False)):
        c = w.look(w.commit({TESTS: w.read(TESTS) + text}, base))
        assert (NEW in c.findings()) == finding, text
    # A module taken out of the root by a comment, and by nothing else.
    line = "import Cleap.Tests.E5RogueInstance\n"
    c = w.look(w.commit({TESTS: once(w.read(TESTS), line, "-- " + line)}))
    assert c.findings() == {"Cleap/Tests/E5RogueInstance.lean": "OMISSION"}


def test_isolated(w: World) -> None:
    """Negative tests that stand apart on purpose: read as text by a self-test, built by one, or copied from a directory by one."""
    text, lone, copied = "AuditFixtures/I30Text.lean", "AuditFixtures/I30Lone.lean", "scripts/fixtures/i30-bad/Bad.lean"
    files: Files = {text: "def x := 1\n", lone: "def y := 1\n", copied: "def z := 1\n", HAND: once(
        fixture(w, "AuditFixtures.I30Text"), "    (`AuditFixtures.I30Text,", "    (`AuditFixtures.I30Lone, \"\"),\n    (`AuditFixtures.I30Text,")}
    c = w.look(w.commit(files))
    assert c.findings() == {text: "OMISSION", lone: "OMISSION", copied: "STRAY"}
    script = ". scripts/checks-lib.sh\ngrep -q x AuditFixtures/I30Text.lean\nlake build AuditFixtures.I30Lone\ncp -r scripts/fixtures/i30-bad \"$tmp\"\n"
    c = w.look(w.commit({**files, "scripts/checks.d/199-I30.sh": "# group: a\n" + script}))
    assert not c.findings()
    assert [row(c, p).build for p in (text, lone, copied)] == ["script", "explicit", "script"] and row(c, lone).often == "each change"
    # In a comment, or in a script that no check of a change runs, the same words help nobody.
    c = w.look(w.commit({**files, "scripts/checks.d/199-I30.sh": "# group: a\n" + "".join(f"# {l}\n" for l in script.splitlines())}))
    assert c.findings().keys() == {text, lone, copied}
    c = w.look(w.commit({**files, "scripts/i30x/run.sh": script}))
    assert c.findings() == {text: "OMISSION", lone: "OMISSION"} and (row(c, lone).build, row(c, lone).often) == ("explicit", "by hand")


def test_text_lists(w: World) -> None:
    """A text check's list names a forgotten test's file: nothing is built by that."""
    c = w.look(w.commit({NEW: FORGOTTEN, "scripts/classical-free/I30.txt": NEW + "\n", "scripts/checks.d/199-I30.sh": f"# group: a\n. scripts/checks-lib.sh\ngrep -q sorry {NEW}\n"}))
    assert c.findings() == {NEW: "OMISSION"}


def test_rename(w: World) -> None:
    """An old omission under a new name isn't news; a rename that leaves the root behind is a build that can't be."""
    other = "Cleap/Tests/I30Other.lean"
    body = FORGOTTEN + "".join(f"-- line {i}\n" for i in range(9))
    base = w.commit({NEW: body})
    head = w.commit({NEW: None, other: body}, base)
    assert w.change(base, head) == Change((), ((NEW, other),), (), ())
    old, new = "Cleap/Tests/E5RogueInstance.lean", "Cleap/Tests/E5Renamed.lean"
    moved = w.commit({old: None, new: w.read(old)})
    unknown(lambda: w.look(moved), "imports Cleap.Tests.E5RogueInstance, which has no file")
    # The root's line went away with the old name, and none came for the new one.
    lost = w.commit({old: None, new: w.read(old), TESTS: once(w.read(TESTS), "import Cleap.Tests.E5RogueInstance\n", "")})
    assert w.change(BASELINE, lost) == Change((), (), (new,), ())


def test_on_top(w: World) -> None:
    """A new omission beside an old one, and one that comes as another goes: files are compared, and no count."""
    a, b = NEW, "Cleap/Tests/I30Second.lean"
    base = w.commit({a: FORGOTTEN})
    assert w.change(base, w.commit({b: FORGOTTEN + "\ndef second := 2\n"}, base)) == Change((a,), (), (b,), ())
    swap = w.commit({b: "import Lean\n" + "theorem t : True := trivial\n" * 5, TESTS: w.read(TESTS) + "import Cleap.Tests.I30New\n"}, base)
    assert w.change(base, swap) == Change((), (), (b,), (a,))
    assert w.change(base, base) == Change((a,), (), (), ())


def test_stale(w: World) -> None:
    """A compiled module left from an earlier build is no sign that the file is built."""
    head = w.look(w.commit({NEW: FORGOTTEN}))
    with tempfile.TemporaryDirectory() as d:
        want = [r.path for r in head.rows if r.build == "default"]
        for p in (*want[1:], NEW, "Cleap/Tests/I30Gone.lean"):
            f = Path(d, p).with_suffix(".olean")
            f.parent.mkdir(parents=True, exist_ok=True)
            f.touch()
        assert cs.against_build(head, cs.compiled(Path(d))) == cs.Artefacts((want[0],), (NEW,), ("Cleap/Tests/I30Gone.lean",))
        assert row(head, NEW).finding == "OMISSION"
        unknown(lambda: cs.compiled(Path(d, "nothing")), "nothing was built there")


def test_globs(w: World) -> None:
    """The bridge and the source semantics are built whole, so nothing can be forgotten there; the other libraries go by imports."""
    c = w.look(w.commit({"Cleap/Bridge/I30B.lean": "def b := 1\n", "Cleap/Source/I30S.lean": "def s := 1\n", "Cleap/Std/I30D.lean": "def d := 1\n", "KicsLean/I30K.lean": "def k := 1\n"}))
    assert c.findings() == {"Cleap/Std/I30D.lean": "OMISSION", "KicsLean/I30K.lean": "OMISSION"}


def test_strays(w: World) -> None:
    """Under scripts/, only a file that nothing names; its own instructions are enough."""
    c = w.look(w.commit({"scripts/i30x/a.lean": "def a := 1\n", "scripts/i30x/b.lean": "/-! `lake env lean scripts/i30x/b.lean` -/\n"}))
    assert c.findings() == {"scripts/i30x/a.lean": "STRAY"} and row(c, "scripts/i30x/b.lean").build == "document"


def test_unknown(w: World) -> None:
    """What can't be read gives no answer: neither a finding nor its absence."""
    unknown(lambda: w.look("f" * 40), "git rev-parse")
    lake = w.read("lakefile.toml")
    for files, text in (({TESTS: "import\n1\n"}, "the header of CleapTests.lean"), ({"lakefile.toml": lake + "\n[["}, "lakefile.toml"), ({"lakefile.toml": None}, "at the top"),
                        ({"lakefile.toml": once(lake, '"coverage"]', '"coverage", "other"]')}, "neither libraries nor executables"),
                        ({"BenchY4.lean": None}, "which has no file")):
        head = w.commit(dict(files))
        unknown(lambda: w.look(head), text)
        r = subprocess.run([sys.executable, cs.__file__, "--repo", w.path, "--json", head], capture_output=True, text=True, check=False)
        assert r.returncode == 2 and text in json.loads(r.stdout)["unknown"], (r.stdout, r.stderr)


def test_command(w: World) -> None:
    """Exit codes, both forms, and no write: neither to the clone nor beside the script."""
    head = w.commit({NEW: FORGOTTEN})

    def state() -> list[tuple[str, int]]:
        return sorted((str(p), p.lstat().st_mtime_ns) for d in (w.path, str(ROOT / "scripts")) for p in Path(d).rglob("*") if not p.is_dir())
    old = state()
    for args, code, said in ((["--all", BASELINE], 0, "CleapTests.lean"), ([head], 1, "OMISSION"), (["--against", BASELINE, head], 1, "introduced: 1"), (["--against", head, head], 0, "in the base already: 1")):
        runs = {subprocess.run([sys.executable, cs.__file__, "--repo", w.path, *args], capture_output=True, text=True, check=False).stdout for _ in range(2)}
        r = subprocess.run([sys.executable, cs.__file__, "--repo", w.path, "--json", *args], capture_output=True, text=True, check=False)
        assert len(runs) == 1 and said in runs.pop() and r.returncode == code and json.loads(r.stdout)["census"], (args, r.stderr)
    assert state() == old


def main() -> int:
    tests = [f for n, f in sorted(globals().items()) if n.startswith("test_")]
    failed = 0
    with tempfile.TemporaryDirectory(prefix="i30-test-") as d:
        git(str(ROOT), "clone", "-q", "--shared", "--no-checkout", str(ROOT), f"{d}/repo")
        w = World(f"{d}/repo")
        for f in tests:
            try:
                f(w)
                print(f"ok    {f.__name__}")
            except Exception:
                failed += 1
                print(f"FAIL  {f.__name__}\n{traceback.format_exc()}")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
