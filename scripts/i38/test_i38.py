#!/usr/bin/env python3
"""Step I38's cases on a small package, with Lake itself: `python3 scripts/i38/test_i38.py [-k NAME]` (about 2 minutes, Lean on PATH).

Every green run goes through `Case.both`: the two arms give the same verdict and compile the same targets, their pruned stores
are the same by path and content, and a clean consumer builds nothing from either. The reader's own refusals are tested in scripts/test_lake_live.py.
"""
from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
import tempfile
import time
import unittest
from collections.abc import Callable
from pathlib import Path

import arms
import cold
import lake_live
from lake_live import Refused

LAKEFILE = """name = "small"
defaultTargets = ["T", "tool"]
restoreAllArtifacts = true

[[lean_lib]]
name = "T"

[[lean_exe]]
name = "tool"
root = "Tool"
supportInterpreter = true
"""
SOURCES = {
    "lakefile.toml": LAKEFILE, "lean-toolchain": (arms.SCRIPTS.parent / "lean-toolchain").read_text(),
    "T.lean": "import T.A\nimport T.B\nimport T.C\n",
    "T/A.lean": "def T.A.val : Nat := 1\n",
    "T/B.lean": "import T.A\ndef T.B.val : Nat := T.A.val + 1\n#guard T.A.val = 1\n",
    "T/C.lean": "module\npublic def T.C.val : Nat := 3\n",         # a module of the module system: three .olean files
    "Tool.lean": "import T\ndef main : IO Unit := IO.println (T.A.val + T.C.val)\n",
}


class Case(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = Path(tempfile.mkdtemp(prefix="i38-"))
        self.addCleanup(shutil.rmtree, self.dir, ignore_errors=True)
        self.sources = dict(SOURCES)

    def tree(self, name: str) -> Path:
        """A fresh checkout."""
        tree = self.dir / name / "tree"
        shutil.rmtree(tree, ignore_errors=True)
        for path, text in self.sources.items():
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            (tree / path).write_text(text)
        return tree

    def store(self, name: str) -> Path:
        (self.dir / name / "store").mkdir(parents=True, exist_ok=True)
        return self.dir / name / "store"

    def one(self, arm: arms.ArmName, extra: tuple[str, ...] = ()) -> arms.Outcome:
        return arms.run(arm, self.tree(arm), self.store(arm), self.dir / arm, extra=extra)

    def consumer(self, store: Path) -> tuple[int, str]:
        return arms.consume(self.tree("consumer"), arms.fresh_copy(store, self.dir / "consumed"))

    def same_and_served(self) -> None:
        self.assertEqual(arms.compare(self.store("a"), self.store("b")), arms.Difference((), (), (), ()))
        for arm in arms.ARMS:
            code, text = self.consumer(self.store(arm))
            self.assertEqual(code, 0, text)

    def both(self, green: bool = True, compiled: int | None = None, extra: tuple[str, ...] = ()) -> tuple[arms.Outcome, arms.Outcome]:
        a, b = self.one("a", extra), self.one("b", extra)
        self.assertEqual((a.green, b.green), (green, green), a.text + b.text)
        self.assertEqual(sorted(a.built), sorted(b.built))
        if compiled is not None:
            self.assertEqual(len(b.built), compiled, b.text)
        if green:
            self.same_and_served()
        return a, b


class Builds(Case):
    def test_empty_all_partial(self) -> None:
        self.both()                                             # empty store
        everything = arms.digests(self.store("b"))
        self.both(compiled=0)                                   # all hits: and the store stays as it was
        self.assertEqual(arms.digests(self.store("b")), everything)
        self.sources["T/C.lean"] += "public def T.C.more : Nat := 4\n"
        _, b = self.both()                                      # partial miss
        self.assertNotIn("T.A", b.built)
        self.assertIn("T.C", b.built)

    def test_renamed_and_deleted_targets(self) -> None:
        self.both()
        before = arms.records(self.store("b")).keys()
        self.sources["T/D.lean"] = self.sources.pop("T/B.lean").replace("T.B", "T.D")
        self.sources["T.lean"] = "import T.A\nimport T.D\nimport T.C\n"
        self.both()
        self.assertTrue(before - arms.records(self.store("b")).keys(), "the old module's record stayed")
        self.sources.pop("Tool.lean")                           # the executable goes, and its records with it
        self.sources["lakefile.toml"] = LAKEFILE.split("[[lean_exe]]")[0].replace(', "tool"', "")
        self.both(compiled=0)
        self.assertFalse([p for p in (self.store("b") / "artifacts").iterdir() if not p.suffix], "the executable stayed")

    def test_changed_tool_options(self) -> None:
        self.both()
        self.sources["lakefile.toml"] = LAKEFILE.replace('name = "T"\n', 'name = "T"\nmoreLeancArgs = ["-O0"]\n')
        _, b = self.both()                                      # the object files alone
        self.assertTrue(b.built and all(":" in t for t in b.built), b.built)
        self.sources["lakefile.toml"] = LAKEFILE.replace("[[lean_lib]]", "[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]")
        _, b = self.both()
        self.assertIn("T.A", b.built)

    def test_extra_stale_mapping(self) -> None:
        self.both()
        for arm in arms.ARMS:
            scope = next((self.store(arm) / "outputs").iterdir())
            shutil.copy(next(scope.iterdir()), scope / f"{'0' * 16}.json")       # of no target, though it names files that stay
            (self.store(arm) / "artifacts" / "feedfeedfeedfeed.olean").write_text("left over")
        self.both(compiled=0)
        self.assertNotIn("0" * 16, arms.records(self.store("b")))

    def test_two_modules_of_one_text(self) -> None:
        """Lake's input hash has the module's name in it, or two traces say the same: no conflict either way."""
        self.sources["T/A2.lean"] = self.sources["T/A3.lean"] = "theorem t : 1 = 1 := rfl\n"
        self.sources["T.lean"] += "import T.A2\n"
        self.both()

    def test_module_beside_the_targets(self) -> None:
        """A module of a library that is no default target, reached by an import alone. Lake's `-o` lists a module when its code
        generation is asked for (`Module.recBuildIRArts`), and every import asks for it (`Module.fetchExportInfo` goes through
        `computeMetaExportInfo`). So the list isn't short of it; were it, today's way would prune a record that is needed."""
        self.sources["lakefile.toml"] = LAKEFILE.replace('defaultTargets = ["T", "tool"]', 'defaultTargets = ["T"]') + '\n[[lean_lib]]\nname = "Side"\n'
        for header in ("", "module\n"):
            with self.subTest(header):
                self.sources["Side.lean"] = f"{header}public def side : Nat := 9\n"
                self.sources["T/C.lean"] = f"{header}import Side\npublic def T.C.val : Nat := 3\n"
                self.sources["T.lean"] = f"{header}import T.C\n"
                _, b = self.both()
                self.assertIn("Side", b.built)


class Red(Case):
    def test_failed_builds_publish_nothing(self) -> None:
        self.both()
        for change in ("theorem T.B.w : True := sorry\n", "#guard T.A.val = 2\n"):     # a warning, a failing test
            with self.subTest(change):
                kept = dict(self.sources)
                self.sources["T/B.lean"] += change
                self.both(green=False)
                self.assertFalse((self.dir / "b" / "list").exists())
                with self.assertRaisesRegex(Refused, "ended with 1"):
                    lake_live.collect(self.dir / "b" / "token", self.dir / "b" / "tree/.lake/build", 1)
                self.sources = kept

    def test_no_comparison_of_a_red_cold_build(self) -> None:
        """Either way's failure is enough, and it is seen before a store is copied or pruned: here there is none."""
        for red in arms.ARMS:
            for arm in arms.ARMS:
                (self.dir / arm).mkdir(exist_ok=True)
                (self.dir / arm / "cold.status").write_text("1" if arm == red else "0")
            with self.subTest(red):
                self.assertEqual(cold.compare(self.dir), 1)
                self.assertFalse((self.dir / "a" / "pruned").exists())

    def test_interrupted(self) -> None:
        """A build that is killed has traces and no live set; its directory can't be used again either."""
        began = self.dir / "began"
        self.sources["T/B.lean"] += f'#eval do\n  IO.FS.writeFile "{began}" ""\n  IO.sleep 60000\n'
        tree, store, token = self.tree("b"), self.store("b"), self.dir / "b" / "token"
        lake_live.begin(token, tree / ".lake/build")
        p = subprocess.Popen(["lake", "build", "--wfail"], cwd=tree, env=arms.environment(store), start_new_session=True,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        while not began.exists():
            time.sleep(0.05)
        os.killpg(p.pid, signal.SIGKILL)
        self.assertNotEqual(p.wait(), 0)
        self.assertTrue(list((tree / ".lake/build").rglob("*.trace")), "the case is empty: nothing was built before it ended")
        with self.assertRaisesRegex(Refused, "ended with"):
            lake_live.collect(token, tree / ".lake/build", p.returncode)
        with self.assertRaisesRegex(Refused, "there before the build"):
            lake_live.begin(token, tree / ".lake/build")
        # `collect` can't know a false exit code, but the pruner then finds no more than the store has, and a consumer builds
        live = lake_live.collect(token, tree / ".lake/build", 0)
        lake_live.prune(store, live)
        self.assertEqual(self.consumer(store)[0], 3)


class Early(Case):
    """An early store that arrives before, during and after the ordinary build, by early_build.py itself."""

    def race(self, arm: arms.ArmName, early_store: Path, when: str) -> arms.Outcome:
        early, began, go = self.dir / arm / "early", self.dir / "began", self.dir / "go"
        for f in (began, go):
            f.unlink(missing_ok=True)
        shutil.rmtree(early, ignore_errors=True)
        early.mkdir(parents=True)
        waiting = arms.fresh_copy(early_store, self.dir / arm / "waiting")

        def arrive() -> None:
            while not began.exists():
                time.sleep(0.02)
            waiting.rename(early / "store")
        if when == "before":
            waiting.rename(early / "store")
        if when != "during":
            go.write_text("")
        x = arms.run(arm, self.tree(arm), self.store(arm), self.dir / arm, early, arrive if when == "during" else None)
        if when == "after":
            early.mkdir(exist_ok=True)
            waiting.rename(early / "store")
        return x

    def test_each_time(self) -> None:
        wait = f'IO.FS.writeFile "{self.dir}/began" ""\n  unless (← System.FilePath.pathExists "{self.dir}/go") do IO.sleep 60000\n'
        self.sources["T/C.lean"] = f"#eval do\n  {wait}def T.C.val : Nat := 3\n"
        (self.dir / "go").write_text("")
        source = self.store("source")
        self.assertTrue(arms.run("a", self.tree("source"), source, self.dir / "source").green)
        for when, told in (("before", "used"), ("during", "used"), ("after", "late")):
            with self.subTest(when):
                for arm in arms.ARMS:
                    shutil.rmtree(self.store(arm))
                    self.store(arm)
                    x = self.race(arm, source, when)
                    self.assertTrue(x.green, x.text)
                    self.assertIn(f'"outcome": "{told}"', x.text)
                    if when == "during":
                        self.assertIn("T.A", x.built, "the case is empty: the first build had made nothing")
                (self.dir / "go").write_text("")
                self.same_and_served()


class Completeness(Case):
    def collected(self) -> dict[str, lake_live.Entry]:
        return lake_live.collect(self.dir / "b" / "token", self.dir / "b" / "tree/.lake/build", 0)

    def test_missing_trace_and_record(self) -> None:
        self.both()
        build, store = self.dir / "b" / "tree/.lake/build", self.store("b")
        trace, key = build / "lib/lean/T/A.trace", ""
        text = trace.read_text()
        key = json.loads(text)["depHash"]
        # 1. The trace alone is gone: its output betrays it, though the record is still in the store.
        trace.unlink()
        self.assertIn(key, arms.records(store))
        with self.assertRaisesRegex(Refused, "no trace, e.g. lib/lean/T/A.olean"):
            self.collected()
        # 2. The trace and its outputs are gone. The reader can't know; the consumer does, before anything is published.
        for f in (build / "lib/lean/T").glob("A.*"):
            f.unlink()
        short = arms.fresh_copy(store, self.dir / "short")
        lake_live.prune(short, self.collected())
        code, out = self.consumer(short)
        self.assertEqual(code, 3, out)
        self.assertIn("T.A", out)

    def test_perturbed_store(self) -> None:
        self.both()
        live, whole = self.collected(), arms.digests(self.store("b"))
        key = json.loads((self.dir / "b" / "tree/.lake/build/lib/lean/T/A.trace").read_text())["depHash"]
        name = next(f for f in live[key].files() if f.endswith(".olean"))
        scope = next((self.store("b") / "outputs").iterdir()).name

        def bad(change: Callable[[Path], object], refusal: str) -> None:
            store = arms.fresh_copy(self.store("b"), self.dir / "bad")
            (store / "artifacts" / "extra.olean").write_text("x")            # something that a prune would delete
            change(store)
            before = arms.digests(store)
            with self.assertRaisesRegex(Refused, refusal):
                lake_live.prune(store, live)
            self.assertEqual(arms.digests(store), before, "a refusal changed the store")
        record = f"outputs/{scope}/{key}.json"
        bad(lambda s: (s / "artifacts" / name).unlink(), "artifacts of live mappings are not in the store")
        bad(lambda s: (s / record).unlink(), "is not in the store")
        bad(lambda s: (s / record).write_text("{"), "not JSON")
        bad(lambda s: (s / record).write_text((s / record).read_text().replace(name, "0" * 16 + ".olean")), "outputs for this input differ")
        bad(lambda s: (s / record).write_text((s / record).read_text().replace("2026-02-25", "2026-02-26")), "version mark")
        bad(lambda s: (s / "outputs" / "another").mkdir(), "exactly one scope")
        self.assertEqual(arms.digests(self.store("b")), whole)

        # A consumer sees a lost file. Lake doesn't see another content under the same name, since it trusts the name; whoever
        # loads the module does, as the check jobs load every module. The same holds for today's way.
        lost = arms.fresh_copy(self.store("b"), self.dir / "lost")
        (lost / "artifacts" / name).unlink()
        self.assertEqual(self.consumer(lost)[0], 3)
        changed = arms.fresh_copy(self.store("b"), self.dir / "changed")
        (changed / "artifacts" / name).write_bytes(b"not an olean")
        self.assertEqual(self.consumer(changed)[0], 0)
        client = self.dir / "consumer" / "tree" / "Client.lean"
        client.write_text("import T.A\n#guard T.A.val = 1\n")
        for store, loads in ((changed, False), (self.store("b"), True)):
            if loads:
                self.assertEqual(self.consumer(store)[0], 0)
                client.write_text("import T.A\n#guard T.A.val = 1\n")
            r = subprocess.run(["lake", "env", "lean", client.name], cwd=client.parent, env=arms.environment(store), capture_output=True, text=True)
            self.assertEqual(r.returncode == 0, loads, r.stdout + r.stderr)
        self.assertEqual(arms.compare(self.store("b"), changed).contents, (f"artifacts/{name}",))


if __name__ == "__main__":
    unittest.main()
