#!/usr/bin/env python3
"""The offline half of the rehearsal: the judge, the answers' reader, the guard of the target, and a trial against a host of local Git."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from dataclasses import dataclass, field
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import landing  # noqa: E402
import rehearse as r  # noqa: E402

YES, NO = r.Answer(200, "", 0, 1), r.Answer(405, "behind", 0, 1)


def c(sha: str, *parents: str) -> r.Commit:
    return r.Commit(sha, parents)


@dataclass(frozen=True)
class Local(r.Hosted):
    """The host's part played by a bare repository. `strict` is judged at the write."""
    strict: bool = False
    prs: dict[int, tuple[str, str]] = field(default_factory=dict)
    seen: dict[int, str] = field(default_factory=dict)              # the head of a change whose branch is gone
    closed: set[int] = field(default_factory=set)

    def shown(self, number: int) -> landing.Shown:
        """As documented: a change counts as merged when the head it shows is reachable from its base; a closed one stays closed."""
        head, base = self.prs[number]
        words = self.git("ls-remote", "origin", f"refs/heads/{head}").split()
        sha = words[0] if words else self.seen[number]
        merged = number not in self.closed and landing.Repo(self.clone).reaches(self.tip(base), sha)
        return landing.Shown(sha, merged, not merged and number not in self.closed)

    def close(self, number: int) -> None:
        self.closed.add(number)

    def delete(self, branch: str) -> None:
        number = next(k for k, v in self.prs.items() if v[0] == branch)
        self.seen[number] = self.shown(number).head
        self.closed.add(number)
        super().delete(branch)

    def open(self, head: str, base: str, title: str) -> int:
        self.prs[len(self.prs) + 1] = (head, base)
        return len(self.prs)

    def green(self, sha: str) -> bool:
        return True

    def merge(self, number: int, sha: str, zero: float) -> r.Answer:
        head, base = self.prs[number]
        for _ in range(20):
            self.git("fetch", "-q", "origin", f"refs/heads/{base}")
            tip = self.git("ls-remote", "origin", f"refs/heads/{base}").split()[0]
            behind = subprocess.run(["git", "merge-base", "--is-ancestor", tip, sha], cwd=self.clone, check=False).returncode != 0
            if self.strict and behind:
                return r.Answer(405, "behind", 0, 0)
            tree = self.git("merge-tree", "--write-tree", tip, sha)
            new = self.git("commit-tree", tree, "-p", tip, "-p", sha, "-m", "m")
            try:
                self.git("push", "-q", f"--force-with-lease=refs/heads/{base}:{tip}", "origin", f"{new}:refs/heads/{base}")
                return r.Answer(200, "", 0, 0)
            except RuntimeError:
                continue
        raise AssertionError("never landed")


class Judge(unittest.TestCase):
    def test_verdicts(self) -> None:
        one, both = (c("m", "0", "a"),), (c("m", "0", "a"), c("n", "m", "b"))
        self.assertEqual(r.judge("0", (), ("a", "b"), (NO, NO))[0], "none")
        self.assertEqual(r.judge("0", one, ("a", "b"), (YES, NO))[0], "one")
        self.assertEqual(r.judge("0", both, ("a", "b"), (YES, YES))[0], "both")

    def test_incidents(self) -> None:
        for line, answers in (((), (YES, NO)), ((c("m", "0", "a"),), (NO, NO)), ((c("m", "0", "x"),), (YES, NO)), ((c("m", "0"),), (YES, NO)),
                              ((c("m", "9", "a"),), (YES, NO)), ((c("m", "0", "a"), c("n", "m", "a")), (YES, NO))):
            self.assertEqual(r.judge("0", line, ("a", "b"), answers)[0], "incident", (line, answers))

    def test_bound(self) -> None:
        self.assertAlmostEqual(r.upper_bound(200), 0.0149, 4)

    def test_target(self) -> None:
        self.assertEqual(r.disposable("o/merge-rehearsal"), "o/merge-rehearsal")
        for bad in ("o/cleap", "o/Cleap-2", "cleap", "o/", "/x", "a/b/c"):
            self.assertRaises(ValueError, r.disposable, bad)

    def test_answer(self) -> None:
        a = r.answer('HTTP/2.0 405 Method Not Allowed\r\nX: y\r\n\r\n{"message":"Head branch is out of date"}', 0.1, 0.2)
        self.assertEqual((a.status, a.message, a.ok), (405, "Head branch is out of date", False))
        self.assertRaises(RuntimeError, r.answer, "", 0, 0)


def world(d: Path, strict: bool) -> Local:
    bare, clone = d / "o" / "scratch", d / "clone"

    def git(*args: str) -> None:
        subprocess.run(["git", *args], check=True, capture_output=True)
    git("init", "-q", "--bare", "-b", "main", str(bare))
    git("clone", "-q", str(bare), str(clone))
    for k, v in (("user.name", "t"), ("user.email", "t@example.invalid")):
        git("-C", str(clone), "config", k, v)
    git("-C", str(clone), "commit", "-q", "--allow-empty", "-m", "0")
    git("-C", str(clone), "push", "-q", "origin", "HEAD:main")
    h = Local("o/scratch", clone, strict)
    r.setup(h, {"strict": 3})
    return h


class Batch(unittest.TestCase):
    def test_batch(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            h, log = world(Path(d), True), Path(d) / "log"
            self.assertEqual(r.batch(h, "strict-000", log, False, False, 5), landing.Report((1, 2, 3), (), ()))
            self.assertEqual(r.batch(h, "strict-001", log, False, True, 5).landed, (5, 6, 7))
            again = json.loads(log.read_text().splitlines()[-1])["again"]
            self.assertEqual(again["status"], 405)
            rep = r.batch(h, "strict-002", log, True, False, 3)
            self.assertEqual((rep.landed, rep.waiting, len(rep.look)), ((), (), 3), rep)

    def test_push(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            h = world(Path(d), True)
            self.assertTrue(r.push(h, "strict-000", Path(d) / "log"))


class Trials(unittest.TestCase):
    def trial(self, strict: bool, turn: bool) -> list[str]:
        with tempfile.TemporaryDirectory() as d:
            h, log = world(Path(d), strict), Path(d) / "log"
            names, ask = r.lanes("strict", 0, 3), r.in_turn if turn else r.at_once
            r.pairs(h, names[:1], ask, log, 1, 0, 2, lambda v: False)
            r.pairs(h, names, ask, log, 1, 0, 2, lambda v: False)      # the first one isn't done again
            self.assertEqual(r.done(log), set(names))
            self.assertIn("| strict |", r.summary(log))
            return [json.loads(x)["verdict"] for x in log.read_text().splitlines()]

    def test_the_race_is_seen(self) -> None:
        self.assertEqual(self.trial(False, True), ["both"] * 3)
        self.assertEqual(self.trial(False, False), ["both"] * 3)

    def test_strict(self) -> None:
        self.assertEqual(self.trial(True, True), ["one"] * 3)
        self.assertEqual(self.trial(True, False), ["one"] * 3)


if __name__ == "__main__":
    unittest.main()
