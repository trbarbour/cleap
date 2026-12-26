#!/usr/bin/env python3
"""lake_live.py without Lake: every refusal of the reader, and what `compare` tells the build job. In CI's job `scripts` (CQ1).
With Lake itself: scripts/test-lake-store.sh, and step I38's scripts/i38/test_i38.py."""
from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import lake_live
from lake_live import Refused


class Fixture(unittest.TestCase):
    MODULE = {"m": False, "o": ["1.olean"], "i": "1.ilean", "c": "1.c"}

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.build, self.token = Path(tmp.name) / "build", Path(tmp.name) / "token"
        lake_live.begin(self.token, self.build)
        self.put("lib/lean/A", "a" * 16, self.MODULE, ".olean")
        self.put("bin/x", "b" * 16, "2", "")

    def put(self, target: str, key: str, outputs: lake_live.Json, output: str | None, **change: lake_live.Json) -> None:
        path = self.build / target
        path.parent.mkdir(parents=True, exist_ok=True)
        trace = {"schemaVersion": "2025-09-10", "depHash": key, "inputs": [], "outputs": outputs, "log": [], "synthetic": True, **change}
        path.with_name(path.name + ".trace").write_text(json.dumps({k: v for k, v in trace.items() if v != "omit"}))
        if output is not None:
            path.with_name(path.name + output).write_text("")

    def refused(self, why: str) -> None:
        with self.assertRaisesRegex(Refused, why):
            lake_live.collect(self.token, self.build, 0)


class Reader(Fixture):
    def test_good(self) -> None:
        live = lake_live.collect(self.token, self.build, 0)
        self.assertEqual(live, {"a" * 16: lake_live.Entry("module", self.MODULE), "b" * 16: lake_live.Entry("file", "2")})
        self.assertEqual(lake_live.parse(lake_live.render(live)), live)

    def test_malformed_traces(self) -> None:
        cases: list[tuple[str, dict[str, lake_live.Json], str]] = [
            ("another version", {"schemaVersion": "2026-01-01"}, "version mark"), ("no version", {"schemaVersion": "omit"}, "version mark"),
            ("a key too many", {"new": 1}, "with the keys"), ("a key too few", {"log": "omit"}, "with the keys")]
        for name, change, why in cases:
            with self.subTest(name):
                self.put("lib/lean/A", "a" * 16, self.MODULE, None, **change)
                self.refused(why)
        for key in ("A" * 16, "a" * 15, "a" * 17, "../" + "a" * 13, ""):
            with self.subTest(key):
                self.put("lib/lean/A", key, self.MODULE, None)
                self.refused("the input hash is")
        for outputs in (None, "1.olean", {**self.MODULE, "o": []}, {**self.MODULE, "l": "1.ltar"}, {**self.MODULE, "c": "../c"}, {"o": ["1.olean"]}):
            with self.subTest(outputs):
                self.put("lib/lean/A", "a" * 16, outputs, None)
                self.refused("lib/lean/A.trace")
        (self.build / "lib/lean/A.trace").write_text('{"schemaVersion": "2025-09-10", "dep')
        self.refused("cut short")
        (self.build / "lib/lean/A.trace").write_text('{"depHash": "1", "depHash": "2"}')
        self.refused("stated twice")

    def test_file_with_a_modules_outputs(self) -> None:
        self.put("bin/x", "b" * 16, self.MODULE, None)
        self.refused("the outputs of a module where a file is expected")

    def test_ownership(self) -> None:
        for target in ("lib/lean/A.ir", "elsewhere/y", "ir/y.c", "lib/lean/B.trace.nobuild"):
            with self.subTest(target):
                self.put(target, "c" * 16, "3.o", "")
                self.refused("not supported|no known kind")
                shutil.rmtree(self.build / "elsewhere", ignore_errors=True)
                for f in self.build.rglob("*"):
                    if f.is_file() and str(f.relative_to(self.build)).startswith(target):
                        f.unlink()

    def test_one_key_twice(self) -> None:
        self.put("ir/y.o", "b" * 16, "2", "")
        self.assertEqual(len(lake_live.collect(self.token, self.build, 0)), 2)
        self.put("ir/y.o", "b" * 16, "3", "")
        self.refused("has other outputs in another trace")

    def test_pairs(self) -> None:
        self.put("ir/y.c.o.export", "d" * 16, "4.o", None)
        self.refused("traces have no output, e.g. ir/y.c.o.export.trace")
        (self.build / "ir/y.c.o.export").write_text("")
        self.assertEqual(len(lake_live.collect(self.token, self.build, 0)), 3)
        (self.build / "ir/z.c.o.export").write_text("")
        self.refused("outputs have no trace, e.g. ir/z.c.o.export")

    def test_stale(self) -> None:
        os.utime(self.build / "bin/x.trace", ns=(0, self.token.stat().st_mtime_ns - 1))
        self.refused("older than the build")

    def test_evidence(self) -> None:
        with self.assertRaisesRegex(Refused, "ended with -9"):
            lake_live.collect(self.token, self.build, -9)
        with self.assertRaisesRegex(Refused, "there before the build"):
            lake_live.begin(self.token, self.build)
        self.token.write_text(json.dumps({"build": "/elsewhere"}))
        self.refused("another build directory")
        self.token.unlink()
        self.refused("no evidence")

    def test_lists(self) -> None:
        good = lake_live.render(lake_live.collect(self.token, self.build, 0)).splitlines()
        for name, lines in {"another mark": ['"2026-03-17"', *good[1:]], "cut": good[:-1], "one lost": [good[0], *good[2:]], "empty": [good[0], "0"],
                            "twice": [good[0], good[1], good[1], good[2], "3"], "kind": [good[0], good[1].replace("module", "file"), *good[2:]],
                            "no kind": [good[0], good[1].replace('"kind": "module", ', ""), *good[2:]]}.items():
            with self.subTest(name), self.assertRaises(Refused):
                lake_live.parse("\n".join(lines))


class Compare(Fixture):
    """`self.store` is what prune-lake-cache.py left: the records of the two targets and their files."""

    def setUp(self) -> None:
        super().setUp()
        self.store = self.token.parent / "store"
        (self.store / "outputs" / "pkg").mkdir(parents=True)
        (self.store / "artifacts").mkdir()
        self.record("a" * 16, self.MODULE, "1.olean", "1.ilean", "1.c")
        self.record("b" * 16, "2", "2")

    def record(self, key: str, outputs: lake_live.Json, *files: str) -> None:
        (self.store / "outputs" / "pkg" / f"{key}.json").write_text(
            json.dumps({"schemaVersion": "2026-02-25", "service": None, "data": outputs}))
        for f in files:
            (self.store / "artifacts" / f).write_text(f)

    def told(self, outcome: str, why: str = "") -> lake_live.Compared:
        """Through the command, as the workflow runs it: it exits 0 and leaves the store alone, whatever it finds."""
        def listing() -> dict[str, bytes]:
            return {str(p): p.read_bytes() for p in self.store.rglob("*") if p.is_file()}
        before, summary, out = listing(), self.token.parent / "summary", io.StringIO()
        with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), contextlib.redirect_stdout(out):
            self.assertEqual(lake_live.main(["compare", str(self.token), str(self.store), "--build", str(self.build)]), 0)
        self.assertEqual(listing(), before)
        first, second = out.getvalue().splitlines()
        told = lake_live.Compared(**json.loads(first.removeprefix("live-sets: ")))
        self.assertEqual(told.outcome, outcome, told)
        self.assertTrue(why in told.why if why else not told.why, told)
        self.assertEqual(second.startswith("::warning::"), outcome != "same")
        self.assertEqual(summary.read_text().strip(), second.removeprefix("::warning::"))
        return told

    def test_same(self) -> None:
        told = self.told("same")
        self.assertEqual((told.records, told.files), (2, 4))

    def test_a_record_that_the_traces_lack(self) -> None:
        self.record("c" * 16, "3", "3")
        told = self.told("different")
        self.assertEqual((told.records, told.files, told.extra_records, told.extra_files), (2, 4, 1, 1))

    def test_a_record_that_todays_list_lacks(self) -> None:
        (self.store / "outputs" / "pkg" / ("b" * 16 + ".json")).unlink()
        (self.store / "artifacts" / "2").unlink()
        self.told("refused", "not in the store")

    def test_another_output(self) -> None:
        self.record("b" * 16, "5", "5")
        self.told("refused", "outputs for this input differ")

    def test_digest(self) -> None:
        copy = self.token.parent / "copy"
        shutil.copytree(self.store, copy)
        os.utime(copy / "artifacts" / "2", (0, 0))
        self.assertEqual(lake_live.digest(copy), lake_live.digest(self.store))
        self.assertEqual(lake_live.digest(copy)[0], 6)
        (copy / "artifacts" / "2").write_text("3")
        changed = lake_live.digest(copy)
        self.assertNotEqual(changed, lake_live.digest(self.store))
        (copy / "artifacts" / "2").rename(copy / "artifacts" / "9")
        self.assertNotIn(lake_live.digest(copy), (changed, lake_live.digest(self.store)))

    def test_a_fault_of_its_own(self) -> None:
        self.token.unlink()
        self.told("refused", "Refused: no evidence")
        with mock.patch.object(lake_live, "collect", side_effect=ZeroDivisionError("planted\nin two lines")):
            told = lake_live.compare(self.token, self.build, self.store)
        self.assertEqual((told.outcome, told.why), ("refused", "ZeroDivisionError: planted\nin two lines"))


if __name__ == "__main__":
    unittest.main()
