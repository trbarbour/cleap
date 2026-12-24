#!/usr/bin/env python3
"""Tests of preflight.py on synthetic changes to a disposable clone. **Every change here is made up**; the historic ones are in
cases.json. No network. Usage, in a clone, with Lean 4.36.0 on the PATH:

    scripts/i29/test_preflight.py [--cache DIR]      one line for each test; exit 1 at a failure
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import traceback
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import preflight as pf    # noqa: E402
import replay    # noqa: E402
from preflight import Edit, Facts, Report, Tools, Unavailable, judge    # noqa: E402

ROOT: Final = Path(__file__).resolve().parents[2]
BASELINE: Final = "b3d205366e05fb6bdd29e8cdbfbea76871676dc2"
Files = dict[str, str | None]
EXAMPLES, AUDIT, V5, V7 = "Audit/InventoryExamples.lean", "Cleap/Bridge/AuditAllImports.lean", *sorted(pf.E3)
TESTS_ROOT, LIBRARY, HAND = "CleapTests.lean", "Audit/Library.lean", "Audit/Inventory.lean"


def git(cwd: str, *args: str) -> str:
    env = {**os.environ, **{f"GIT_{r}_{k}": v for r in ("AUTHOR", "COMMITTER") for k, v in (("NAME", "t"), ("EMAIL", "t@example.invalid"), ("DATE", "2026-12-24T00:00:00Z"))}}
    return subprocess.run(["git", *args], cwd=cwd, env=env, check=True, capture_output=True, text=True).stdout.strip()


@dataclass
class World:
    path: str
    cache: str
    baseline_program: str
    lock: threading.Lock = field(default_factory=threading.Lock)

    def commit(self, parent: str, files: Files, write: bool = False) -> str:
        """A change on `parent`; `write`: its author ran the tools, as the rules ask."""
        with self.lock:
            git(self.path, "checkout", "-q", "--detach", parent)
            for p, text in files.items():
                f = Path(self.path, p)
                if text is None:
                    f.unlink()
                else:
                    f.parent.mkdir(parents=True, exist_ok=True)
                    f.write_text(text)
            if write:
                subprocess.run([self.baseline_program, "--write", "."], cwd=self.path, check=True, capture_output=True)
                subprocess.run([sys.executable, pf.E3_TOOL], cwd=self.path, check=True)
            git(self.path, "add", "-A")
            git(self.path, "commit", "-q", "-m", "synthetic (#999)")
            return git(self.path, "rev-parse", "HEAD")

    def read(self, path: str) -> str:
        return git(self.path, "show", f"{BASELINE}:{path}") + "\n"

    def look(self, base: str, head: str, *, text_only: bool = False) -> Report:
        return pf.preflight(self.path, base, head, text_only=text_only, cache=self.cache)

    def both(self, a: str, b: str) -> tuple[Report, Report]:
        """Either change first."""
        return self.look(a, b), self.look(b, a)


def example(name: str, imports: str = "Cleap.Category", entry: str | None = "synthetic\n") -> Files:
    """An example module of the bridge, with its entry file."""
    return {f"Cleap/Bridge/{name}.lean": f"import {imports}\n", **({f"Audit/examples/Cleap.Bridge.{name}.entry": entry} if entry is not None else {})}


def after(text: str, line: str, new: str) -> str:
    assert text.count(line + "\n") == 1, line
    return text.replace(line + "\n", line + "\n" + new + "\n")


def edits(r: Report) -> dict[str, Edit]:
    assert isinstance(r.facts.tools, Tools), r.facts.tools
    return {e.path: e for e in r.facts.tools.edits}


def trials(r: Report) -> dict[str, str | None]:
    return {a.path: a.trial for a in r.affected}


def says(r: Report, text: str) -> bool:
    return any(text in w for w in r.verdict.why)


# ---------------------------------------------------------------------------------------------------------------

def test_judge(_: World) -> None:
    """Every combination of a small set of facts: CLEAN only when the tools were asked and nothing at all is wrong."""
    gen, lib, code = EXAMPLES, LIBRARY, "Cleap/X.lean"
    n = 0
    for bits in itertools.product((False, True), repeat=9):
        c_gen, c_e3, c_lib, c_code, additive, left, complains, unfixed, written = bits
        conflicted = frozenset(p for p, on in ((gen, c_gen), (V5, c_e3), (lib, c_lib), (code, c_code)) if on)
        e = (Edit(gen, 1, 0, False, "0" * 40),) if written else ()
        for tools in (Tools(("bad",) if complains else (), e, ("bad",) if unfixed else (), pf.INVENTORY_WRITES), "no lake", None):
            if isinstance(tools, Tools) and (bool(tools.before) != bool(e or unfixed)):
                continue       # the tools complain exactly when they would write, or can't repair
            f = Facts(conflicted, conflicted & {lib} if additive else frozenset(), conflicted if left else frozenset(), tools)
            v = judge(f)
            n += 1
            nothing = not conflicted and not isinstance(tools, str) and (tools is None or not (tools.before or tools.after or tools.edits))
            assert (v.kind == "CLEAN") == nothing, (f, v)
            if v.kind == "REWRITE":
                assert conflicted <= {gen, V5} and not f.left
                if isinstance(tools, Tools):
                    assert ("review stays" in v.repair) == (V5 not in conflicted) and not tools.after
            if v.kind == "JOIN":
                assert lib in conflicted and additive and not c_code and not f.left and not (isinstance(tools, Tools) and tools.after)
            assert (v.kind == "UNKNOWN") == (isinstance(tools, str) and not f.left and not c_code and (additive or not c_lib))
    print(f"    ({n} combinations)")


def test_orders(w: World) -> None:
    """Two examples beside each other: a conflict in generated files alone, the same repair whichever lands first."""
    a, b = (w.commit(BASELINE, example(n), write=True) for n in ("I29Aa", "I29Ab"))
    x, y = w.both(a, b)
    for r in (x, y):
        assert r.verdict.kind == "REWRITE" and "review stays" in r.verdict.repair, r.verdict
        assert r.facts.conflicted == {EXAMPLES, AUDIT} and all(p.owners == ("#999",) for p in r.affected)
    assert trials(x) == trials(y) and None not in trials(x).values()
    assert [e.order_only for r in (x, y) for e in edits(r).values()] == [True, True], "one of the two orders is wrong, and only in order"


def test_apart(w: World) -> None:
    """Two examples far apart in the lists: clean, and right without a repair."""
    a, b = (w.commit(BASELINE, example(n), write=True) for n in ("A00I29", "Z99I29"))
    for r in w.both(a, b):
        assert r.verdict.kind == "CLEAN" and not r.facts.conflicted, r.verdict


def tests_change(w: World, name: str, line: str, write: bool = True) -> str:
    return w.commit(BASELINE, {f"Cleap/Tests/{name}.lean": "import Cleap.Category\n", f"Audit/examples/Cleap.Tests.{name}.entry": "synthetic\n",
                               TESTS_ROOT: after(w.read(TESTS_ROOT), line, f"import Cleap.Tests.{name}")}, write=write)


def test_company(w: World) -> None:
    """Two test modules beside each other: the hand-written root conflicts and so do both company modules. The trial passes in
    either order, but the two orders give different files: the order of a hand-written list is a person's to choose."""
    line = [l for l in w.read(TESTS_ROOT).splitlines() if l.startswith("import ")][-1]
    a, b = tests_change(w, "I29Ta", line), tests_change(w, "I29Tb", line)
    x, y = w.both(a, b)
    for r in (x, y):
        assert r.verdict.kind == "JOIN" and "new review" in r.verdict.repair, r.verdict
        assert r.facts.conflicted == {EXAMPLES, AUDIT, V5, V7, TESTS_ROOT} and r.facts.additive >= {TESTS_ROOT}
    tx, ty = trials(x), trials(y)
    assert {p for p in tx if tx[p] != ty[p]} == {V5, V7, TESTS_ROOT}


def test_company_forgotten(w: World) -> None:
    """The author forgot the company modules. The merge is clean, and the text alone says nothing."""
    line = next(l for l in w.read(TESTS_ROOT).splitlines() if l.startswith("import "))
    head = tests_change(w, "I29Tc", line, write=False)
    base = w.commit(BASELINE, {"doc/I29.md": "x\n"})
    assert w.look(base, head, text_only=True).verdict.kind == "CLEAN"
    r = w.look(base, head)
    assert r.verdict.kind == "REWRITE" and "new review" in r.verdict.repair and {V5, V7} <= edits(r).keys(), r.verdict
    assert says(r, "check-e3-company")


def test_company_client(w: World) -> None:
    """One change edits the client, the other the test root; each company module is right on its own, and in the merge."""
    client = "Cleap/Bridge/V5Client.lean"
    a = w.commit(BASELINE, {client: w.read(client) + "\n-- synthetic\n"}, write=True)
    line = next(l for l in w.read(TESTS_ROOT).splitlines() if l.startswith("import "))
    for r in w.both(a, tests_change(w, "I29Td", line)):
        assert r.verdict.kind == "CLEAN", r.verdict


def test_import_graph(w: World) -> None:
    """A clean merge that is wrong: one change makes a module import an audit job, so that it must leave the audit's imports;
    the other adds a module that imports it. Each is right alone. No order or conflict shows it."""
    base = w.commit(BASELINE, example("I29Low"), write=True)
    up = w.commit(base, {"Cleap/Bridge/I29Low.lean": "import Cleap.Category\nimport Cleap.Bridge.AuditAll\n"}, write=False)
    # As its author would: the module is above the audit now, with a reason (`aboveAudit`), and the lists are written again.
    above = "def aboveAudit : List Entry := ["
    up = w.commit(up, {HAND: after(w.read(HAND), above, "    (`Cleap.Bridge.I29Low, \"synthetic\"),"),
                       AUDIT: git(w.path, "show", f"{up}:{AUDIT}").replace("import Cleap.Bridge.I29Low\n", "") + "\n"})
    assert w.look(BASELINE, up).verdict.kind == "CLEAN"
    user = w.commit(base, example("Z99I29User", "Cleap.Bridge.I29Low"), write=True)
    for r in w.both(up, user):
        assert not r.facts.conflicted and r.verdict.kind == "PERSON" and AUDIT in edits(r), r.verdict
        assert says(r, "I19: Cleap.Bridge.Z99I29User is not audited")
    assert w.look(up, user, text_only=True).verdict.kind == "CLEAN"


def test_omitted(w: World) -> None:
    """A module with no entry: no tool can write it."""
    r = w.look(BASELINE, w.commit(BASELINE, example("I29NoEntry", entry=None)))
    assert r.verdict.kind == "PERSON" and says(r, "H2: Cleap.Bridge.I29NoEntry is in no category") and not edits(r)


def test_duplicates(w: World) -> None:
    """Both changes list one module, in two places of a hand-written list: git sees nothing. The inventory names it in
    `Audit/Library.lean`; no tool of the repository does in `CleapTests.lean`, so the preflight looks itself."""
    lib = w.read(LIBRARY)
    listed = re.findall(r"^    \(`Cleap\.Bridge\.\w+, .*\),$", lib, re.M)
    new = listed[0].replace(listed[0].split("`")[1].split(",")[0], "Cleap.Bridge.I29Lib")
    module = {"Cleap/Bridge/I29Lib.lean": "import Cleap.Category\nlibrary_module bridge\n"}
    a, b = (w.commit(BASELINE, {**module, LIBRARY: after(lib, l, new)}) for l in (listed[1], listed[-2]))
    for r in w.both(a, b):
        assert not r.facts.conflicted and r.verdict.kind == "PERSON" and says(r, "H2: Cleap.Bridge.I29Lib is listed twice"), r.verdict
    lines = [l for l in w.read(TESTS_ROOT).splitlines() if l.startswith("import ")]
    c, d = (tests_change(w, "I29Te", l) for l in (lines[2], lines[-3]))
    r = w.look(c, d)
    assert TESTS_ROOT not in r.facts.conflicted and r.verdict.kind == "PERSON" and says(r, "CleapTests.lean imports Cleap.Tests.I29Te twice"), r.verdict
    # Lean's reading of the header counts, not the look of a line.
    root = w.read(TESTS_ROOT)
    spaced = w.look(BASELINE, w.commit(BASELINE, {TESTS_ROOT: after(root, lines[2], lines[2].replace("import ", "import  "))}, write=True))
    assert spaced.verdict.kind == "PERSON" and says(spaced, "twice"), spaced.verdict
    comment = w.look(BASELINE, w.commit(BASELINE, {TESTS_ROOT: f"/-\n{lines[2]}\n-/\n{root}"}, write=True))
    assert comment.verdict.kind == "CLEAN", comment.verdict


def test_deleted(w: World) -> None:
    """A change deletes a generated module. The company's tool makes its module again, and the inventory's lists keep it. The
    inventory refuses to make its own from nothing, so those are a person's."""
    r = w.look(BASELINE, w.commit(BASELINE, {V5: None}))
    e = edits(r)
    assert r.verdict.kind == "REWRITE" and e.keys() == {V5} and e[V5].added > 0 == e[V5].removed, r.verdict
    assert trials(r) == {V5: git(w.path, "rev-parse", f"{BASELINE}:{V5}")}
    for p in (AUDIT, EXAMPLES):
        r = w.look(BASELINE, w.commit(BASELINE, {p: None}))
        assert r.verdict.kind == "PERSON" and says(r, "has no file"), (p, r.verdict)


def test_headers(w: World) -> None:
    """A header that can't be read, in each kind of file whose header is read: a verdict, never a crash."""
    for p, kind, text in ((HAND, "PERSON", f"{HAND} has a header that can't be read once merged"), (TESTS_ROOT, "PERSON", "header"), (EXAMPLES, "REWRITE", "Audit")):
        r = w.look(BASELINE, w.commit(BASELINE, {p: "import\n" + w.read(p)}))
        assert r.verdict.kind == kind and says(r, text), (p, r.verdict)
    # A company module is made again whatever stands in it; the inventory stops at a header that it can't read, so its own file isn't.
    for p, kind in ((V5, "REWRITE"), (AUDIT, "PERSON")):
        r = w.look(BASELINE, w.commit(BASELINE, {p: "/- never closed\n" + w.read(p)}))
        assert r.verdict.kind == kind and says(r, "inventory: cannot read the header"), (p, r.verdict)
    # The same fault in the base already: nothing is said of the change.
    base = w.commit(BASELINE, {HAND: "import\n" + w.read(HAND)})
    r = w.look(base, w.commit(base, {"doc/e.md": "e\n"}))
    assert r.verdict.kind == "UNKNOWN" and says(r, "the base's own"), r.verdict


def test_tool_stops(w: World) -> None:
    """A tool that stops with an exception because of the tree: a person's, and no missing input."""
    for p in (TESTS_ROOT, HAND, "Audit/InventoryMain.lean", "Cleap/Bridge/V5Client.lean"):
        r = w.look(BASELINE, w.commit(BASELINE, {p: None}))
        assert r.verdict.kind == "PERSON", (p, r.verdict)


def test_source_beside_source(w: World) -> None:
    """Both sides add a definition with one name at one place of a source file. No tool would see the double, so it is no JOIN."""
    p = "Cleap/Bridge/V5Client.lean"
    a, b = (w.commit(BASELINE, {p: w.read(p) + f"\ndef i29Same : Nat := {n}\n"}) for n in (1, 2))
    for text_only in (True, False):
        r = w.look(a, b, text_only=text_only)
        assert r.facts.conflicted >= {p} and r.verdict.kind == "PERSON" and not r.facts.additive, r.verdict


def test_elan(w: World) -> None:
    """Lean installed by elan: the toolchain is found in the caller's elan home, and elan's own programs, which would download
    a missing one, are never started."""
    toolchain = w.read("lean-toolchain").strip()
    head = w.commit(BASELINE, {"doc/g.md": "g\n"})
    prefix = subprocess.run(["lean", "--print-prefix"], cwd="/", capture_output=True, text=True, check=True).stdout.strip()
    with tempfile.TemporaryDirectory() as d:
        proxies, kept = Path(d, "elan/bin"), Path(d, "elan/toolchains")
        proxies.mkdir(parents=True)
        kept.mkdir()
        for tool in ("elan", "lean", "lake"):
            (proxies / tool).write_text(f"#!/bin/sh\ntouch {d}/started\nexit 1\n")
            (proxies / tool).chmod(0o755)
        path = os.pathsep.join([str(proxies), *(q for q in os.environ["PATH"].split(os.pathsep) if not Path(q, "lean").exists())])

        def ask() -> subprocess.CompletedProcess[str]:
            return subprocess.run([sys.executable, pf.__file__, "--repo", w.path, "--cache", f"{d}/cache", BASELINE, head],
                                  env={**os.environ, "PATH": path, "ELAN_HOME": f"{d}/elan"}, capture_output=True, text=True, check=False)
        r = ask()
        assert r.returncode == 2 and "downloads nothing" in r.stdout, (r.stdout, r.stderr)
        (kept / toolchain.replace("/", "--").replace(":", "---")).symlink_to(prefix)
        r = ask()
        assert r.returncode == 0 and r.stdout.startswith("CLEAN") and not Path(d, "started").exists(), (r.stdout, r.stderr)


def test_line_endings(w: World) -> None:
    """The inventory compares bytes, so a list with another line ending is written again, and that is an edit of every line."""
    r = w.look(BASELINE, w.commit(BASELINE, {EXAMPLES: w.read(EXAMPLES).replace("\n", "\r\n")}))
    e = edits(r)
    assert r.verdict.kind == "REWRITE" and e.keys() == {EXAMPLES} and e[EXAMPLES].added == e[EXAMPLES].removed > 0 and not e[EXAMPLES].order_only, r
    assert trials(r) == {EXAMPLES: git(w.path, "rev-parse", f"{BASELINE}:{EXAMPLES}")}


def test_fault(w: World) -> None:
    """A fault of the preflight itself isn't an answer about the change: exit 2."""
    head = w.commit(BASELINE, {"doc/f.md": "f\n"})
    code = f"import sys; sys.path.insert(0, {str(Path(pf.__file__).parent)!r}); import preflight as p; p.judge = lambda f: 1 // 0; sys.exit(p.main())"
    r = subprocess.run([sys.executable, "-B", "-c", code, "--text", "--json", "--repo", w.path, BASELINE, head], capture_output=True, text=True, check=False)
    assert r.returncode == 2 and json.loads(r.stdout)["verdict"]["kind"] == "UNKNOWN", (r.stdout, r.stderr)


def test_unrelated(w: World) -> None:
    a = w.commit(BASELINE, {"agda/src/I29.agda": "module I29 where\n", "doc/I29.md": "x\n"})
    b = w.commit(BASELINE, example("I29Un"), write=True)
    for r in w.both(a, b):
        assert r.verdict.kind == "CLEAN" and not r.affected


def test_person(w: World) -> None:
    """An edit on both sides of a proof, a file changed and deleted, and a hand-written list that no longer compiles."""
    f = "Cleap/Category.lean"
    first = w.read(f).splitlines()[0]
    a, b = (w.commit(BASELINE, {f: w.read(f).replace(first, first + x, 1)}) for x in (" -- a", " -- b"))
    r = w.look(a, b)
    assert r.verdict.kind == "PERSON" and r.facts.left == {f} and says(r, f"conflict in {f}, where no tool can check a join")
    gone = w.commit(BASELINE, {"Cleap/Bridge/A10Tests.lean": None, "Audit/examples/Cleap.Bridge.A10Tests.entry": None})
    edited = w.commit(BASELINE, {"Cleap/Bridge/A10Tests.lean": w.read("Cleap/Bridge/A10Tests.lean") + "-- x\n"})
    assert w.look(gone, edited).verdict.kind == "PERSON"
    broken = w.commit(BASELINE, {HAND: w.read(HAND).replace("def fixtureModules : List Entry := [", "def fixtureModules : List Entry := [[", 1)})
    r = w.look(BASELINE, broken)
    assert r.verdict.kind == "PERSON" and says(r, "don't compile once merged"), r.verdict


def test_known_misses(w: World) -> None:
    """What the preflight can't see. A test module that the root doesn't import, and Lean that is wrong only when merged."""
    omitted = w.commit(BASELINE, {"Cleap/Tests/I29Out.lean": "import Cleap.Category\n", "Audit/examples/Cleap.Tests.I29Out.entry": "synthetic\n"}, write=True)
    assert w.look(BASELINE, omitted).verdict.kind == "CLEAN"
    base = w.commit(BASELINE, {**example("I29Def"), "Cleap/Bridge/I29Def.lean": "import Cleap.Category\ndef I29.old := 1\n"}, write=True)
    renamed = w.commit(base, {"Cleap/Bridge/I29Def.lean": "import Cleap.Category\ndef I29.new := 1\n"})
    user = w.commit(base, {**example("Z99I29Uses"), "Cleap/Bridge/Z99I29Uses.lean": "import Cleap.Bridge.I29Def\nexample := I29.old\n"}, write=True)
    assert w.look(renamed, user).verdict.kind == "CLEAN", "the merged Lean doesn't compile: only CI says so"


def unavailable(act: Callable[[], object], text: str) -> None:
    try:
        got = act()
    except Unavailable as e:
        assert text in str(e), e
        return
    raise SystemError(f"an answer without its input: {got}")


def test_unavailable(w: World) -> None:
    """A missing commit, a missing object, a head that has landed, no Lean, another Lean: never CLEAN, never a mismatch."""
    unavailable(lambda: w.look(BASELINE, "f" * 40), "isn't in this clone")
    unavailable(lambda: w.look(BASELINE, f"{BASELINE}~3"), "in the base already")
    head = w.commit(BASELINE, example("I29Miss"), write=True)
    with tempfile.TemporaryDirectory() as d:
        # A clone with the commit and tree of `head`, but without its blobs, which it would have to fetch.
        git(w.path, "config", "uploadpack.allowFilter", "true")
        git(w.path, "branch", "-f", "partial", head)
        git(d, "clone", "-q", "--no-local", "--no-checkout", "--filter=blob:none", "--single-branch", "--branch", "partial", f"file://{w.path}", "c")
        other = git(f"{d}/c", "commit-tree", f"{BASELINE}^{{tree}}", "-p", BASELINE, "-m", "other")
        unavailable(lambda: pf.preflight(f"{d}/c", other, head, cache=w.cache), "git")
        # The programs by which Lean is found, one at a time.
        for name, text, want in (("none", None, "no `lean` and `lake`"), ("other", "#!/bin/sh\necho 'Lean (version 4.25.0, x)'\n", "4.25.0")):
            b = Path(d, name)
            b.mkdir()
            for tool in ("git", "python3"):
                os.symlink(subprocess.run(["which", tool], capture_output=True, text=True, check=True).stdout.strip(), b / tool)
            for tool, script in ((t, text) for t in ("lean", "lake") if text is not None):
                (b / tool).write_text(script)
                (b / tool).chmod(0o755)
            r = subprocess.run([sys.executable, pf.__file__, "--json", "--repo", w.path, BASELINE, head], env={**os.environ, "PATH": f"{b}", "ELAN_HOME": f"{d}/no-elan"}, capture_output=True, text=True, check=False)
            said = json.loads(r.stdout)
            assert r.returncode == 2 and said["verdict"]["kind"] == "UNKNOWN" and want in said["verdict"]["why"][0], (r.stdout, r.stderr)


def test_base_moves(w: World) -> None:
    """`BASE` moves while the tools run: the answer isn't given."""
    a, b = w.commit(BASELINE, {"doc/a.md": "a\n"}), w.commit(BASELINE, {"doc/b.md": "b\n"})
    git(w.path, "branch", "-f", "moving", a)
    ask = pf.ask_tools

    def slow(repo: pf.Repo, tree: str, base: str, cache: str) -> Tools:
        if base == a:
            git(w.path, "branch", "-f", "moving", b)
        return ask(repo, tree, base, cache)
    pf.ask_tools = slow
    try:
        unavailable(lambda: w.look("moving", b), "moved meanwhile")
    finally:
        pf.ask_tools = ask


def test_repeat(w: World) -> None:
    """The same commits give the same report, to the byte, and nothing in the clone changes: files, index, refs or objects."""
    a, b = (w.commit(BASELINE, example(n), write=True) for n in ("I29Ra", "I29Rb"))
    with w.lock:
        def state() -> list[tuple[str, int, int]]:
            return sorted((str(p), p.lstat().st_mtime_ns, p.lstat().st_size) for p in Path(w.path).rglob("*"))
        old = state()
        got = {json.dumps(pf.plain(w.look(a, b))) for _ in range(3)}
        assert len(got) == 1 and state() == old
        env = pf.quiet_env("/nowhere")
        assert not {k for k in env if "TOKEN" in k or "SSH" in k or "PROXY" in k.upper()}


def test_cache_path(w: World) -> None:
    """A cache named relative to the caller's directory, though the program runs in another."""
    head, cache = w.commit(BASELINE, {"doc/d.md": "d\n"}), Path(w.cache).absolute()
    r = subprocess.run([sys.executable, pf.__file__, "--repo", w.path, "--cache", cache.name, BASELINE, head], cwd=cache.parent, capture_output=True, text=True, check=False)
    assert r.returncode == 0 and r.stdout.startswith("CLEAN"), (r.stdout, r.stderr)


def test_no_bytecode(_: World) -> None:
    """Starting either script leaves the checkout that it stands in as it was."""
    with tempfile.TemporaryDirectory() as d:
        shutil.copytree(ROOT / "scripts", f"{d}/scripts", ignore=shutil.ignore_patterns("__pycache__"))
        def names() -> set[Path]:
            return set(Path(d).rglob("*"))
        old, env = names(), {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
        for script in ("preflight.py", "replay.py"):
            subprocess.run([sys.executable, f"{d}/scripts/i29/{script}", "--help"], env=env, check=True, capture_output=True)
        assert names() == old, names() - old


def test_replay_judges(_: World) -> None:
    """A replay fails on a wrong answer, also when the files are right."""
    none: frozenset[str] = frozenset()

    def seen(conflicted: frozenset[str], tools: Tools) -> replay.Seen:
        f = Facts(conflicted, conflicted & {LIBRARY}, none, tools)
        return replay.Seen(Report("b", "h", "s", f, judge(f), ()), 0.0)
    ok, stuck = Tools((), (), (), pf.INVENTORY_WRITES), Tools(("bad",), (), ("bad",), pf.INVENTORY_WRITES)
    for conflicted, want in ((none, "CLEAN"), (frozenset({EXAMPLES}), "REWRITE"), (frozenset({EXAMPLES, LIBRARY}), "JOIN")):
        r = replay.Refresh(1, "c", "h", "m", conflicted, none, True)
        assert replay.expected(r) == want and not replay.wrong(r, seen(conflicted, ok)), want
        assert replay.wrong(r, seen(conflicted, stuck)) == (f"PERSON for {want}",)
        assert replay.wrong(r, replay.Seen("no such commit", 0.0)) and replay.wrong(r, seen(frozenset({V5}), ok))
    unavailable(lambda: replay.conflicts(replay.Seen("no such commit", 0.0)), "no such commit")


def test_written_files(w: World) -> None:
    """The names that --text goes by are those that the program of the tree lists."""
    r = w.look(BASELINE, w.commit(BASELINE, {"doc/c.md": "c\n"}))
    assert isinstance(r.facts.tools, Tools) and r.facts.tools.inventory_writes == pf.INVENTORY_WRITES


ALL: Final[tuple[Callable[[World], None], ...]] = (
    test_judge, test_orders, test_apart, test_company, test_company_forgotten, test_company_client, test_import_graph, test_omitted, test_duplicates, test_deleted, test_headers, test_tool_stops, test_source_beside_source, test_elan, test_line_endings, test_fault,
    test_unrelated, test_person, test_known_misses, test_unavailable, test_cache_path, test_no_bytecode, test_replay_judges, test_written_files)
ALONE: Final = (test_base_moves, test_repeat)       # these replace a function, or watch the whole clone


def main() -> int:
    a = argparse.ArgumentParser()
    a.add_argument("--cache")
    o = a.parse_args()
    assert {f.__name__ for f in (*ALL, *ALONE)} == {n for n in globals() if n.startswith("test_")}, "a test isn't listed"
    with tempfile.TemporaryDirectory(prefix="i29-test-") as d:
        git(str(ROOT), "clone", "-q", "--shared", "--no-checkout", str(ROOT), f"{d}/repo")
        git(f"{d}/repo", "checkout", "-q", "--detach", BASELINE)
        cache = o.cache or f"{d}/cache"
        w = World(f"{d}/repo", cache, pf.program(pf.Repo.open(f"{d}/repo", d), BASELINE, BASELINE, cache))

        def one(f: Callable[[World], None]) -> str | None:
            try:
                f(w)
                return None
            except (Exception, SystemError):
                return traceback.format_exc()
        with ThreadPoolExecutor(4) as pool:
            results = list(pool.map(one, ALL)) + [one(f) for f in ALONE]
    for f, r in zip((*ALL, *ALONE), results):
        print(f"{'ok  ' if r is None else 'FAIL'}  {f.__name__}" + (f"\n{r}" if r else ""))
    return int(any(results))


if __name__ == "__main__":
    sys.exit(main())
