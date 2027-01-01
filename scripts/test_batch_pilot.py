#!/usr/bin/env python3
"""The tests of scripts/batch_pilot.py. The scheduler's own are scripts/i35/test_batch.py.

`test_pure`: the rules, the verdict of a red run, the journal, the commit of a batch. `test_own_scripts`: which scripts are a study's own. `test_landings`: the whole loop against a
stand-in for GitHub over a real repository, which refuses a merge request as `main`'s protection does.
"""
from __future__ import annotations

import contextlib
import io
import itertools
import os
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, field, replace
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Final
from unittest import mock

import batch_pilot as pilot
from batch_pilot import (KINDS, PARAMS, File, GitHub, Idle, Job, Measured, Pulse, build, encode, ended, enough, exactly, measure, message, report, serially,
                         why_red)
import batch
import integrate
import integration_record as record
import main_checks
import pair
from batch import Candidate, Conflict, Entry, Form, Line, Member


def test_pure() -> None:
    def entry(n: int, alone: str | None = None) -> Entry:
        return Entry(n, f"h{n}", f"r{n}", float(n), alone=alone)

    def form(*es: Entry, joins: batch.Joins = lambda ms, e: None) -> Form:
        f = batch.form(es, 100.0, PARAMS, frozenset(), frozenset(), joins)
        assert isinstance(f, Form)
        return f
    five = [entry(n) for n in range(1, 6)]
    ten = [entry(n) for n in range(1, 11)]
    assert [e.pr for e in form(*ten).members] == list(range(1, 9)) and enough(form(*ten)), "eight, the oldest, at once"
    assert enough(form(*five[:2])), "two that fit are enough"
    assert not enough(form(five[0])), "one is landed alone"
    assert not enough(form(five[0], entry(2, "audit"))), "one to be tested alone doesn't count"
    first = [entry(0, "audit"), *five]
    assert not enough(form(*first)), "the oldest goes alone when it must"
    assert not enough(form(*five, joins=lambda ms, e: "both touch x")), "nobody fits"

    # The stop rules.
    def m(red: bool = False, around: float | None = 200.0, whole: float = 600.0) -> Measured:
        return Measured((1, 2, 3, 4), 0.0, (600.0,) * 4, (500.0, 1000.0, 1500.0, 2000.0), whole, 2000.0, red, 1, around)
    assert ended([]) is None and ended([m()] * 11) is None, "their number ends nothing (Tim, 26 December)"
    assert ended([m(red=True), m()]) is None and ended([m(red=True), m(), m(red=True)]) == "2 red batches"
    assert m(around=84.0 + 3 * 180).each == 180 and ended([m(around=84.0 + 3 * 180)]) is None and ended([m(around=84.0 + 3 * 181)]) is not None
    assert ended([m(whole=9000.0)] * 2) is None and ended([m(whole=2100.0)] * 3) == "3 batches took the queue 5 minutes longer than one at a time"
    assert ended([m(whole=2100.0), m(whole=2100.0), m(whole=1800.0)]) is None, "the total counts, not one batch"
    assert serially([10.0, 20.0]) == (94.0, 198.0)

    # A red run. The text is the one of run 51736646315, job "self-test (d)".
    refused = "2026-12-25T06:07:51.0673845Z curl: (22) The requested URL returned error: 503\n2026-12-25T06:07:51.0706502Z ##[error]Process completed with exit code 22.\n"
    ok, all_red = Job("build", "success", None), Job("all green", "failure", "x", "")
    down, broken = Job("self-test (d)", "failure", "Restore", refused), Job("audit", "failure", "Audit", "error: no")
    assert why_red([ok, all_red, down])[0] == "transient" and why_red([ok, down, broken])[0] == "product" and why_red([broken])[0] == "product"
    assert why_red([all_red])[0] == "unknown" and why_red([Job("a", "timed_out", None)])[0] == "unknown" and why_red([Job("a", "failure", None)])[0] == "unknown"
    assert why_red([Job("a", "cancelled", None), broken])[0] == "cancelled"
    assert why_red([replace(down, log=refused.replace("503", "404"))])[0] == "product", "a file that isn't there may be the change's doing"
    # The store's step out of time (I42). The runner's texts, from its source: CompositeActionHandler.cs says the first,
    # StepsRunner.cs the second. No run has shown either yet.
    late = "2026-12-25T15:18:57.0000000Z ##[error]The action has timed out.\n"
    outer = "2026-12-25T15:18:57.0000000Z ##[error]The action 'Run ./.github/actions/restore-build' has timed out after 5 minutes.\n"
    slow = Job("self-test (a)", "failure", "Run ./.github/actions/restore-build", late)
    assert why_red([ok, all_red, slow]) == ("transient", "self-test (a): the store didn't come in time")
    assert why_red([slow, down])[0] == "transient" and why_red([slow, broken])[0] == "product"
    assert why_red([replace(slow, failed_step="Audit")])[0] == "product", "only the step that fetches the store"
    assert why_red([replace(slow, log=outer)])[0] == "transient"
    assert why_red([replace(slow, log=outer.replace("restore-build", "other"))])[0] == "product"
    assert why_red([replace(slow, log="##[error]the replay compiled 3 modules")])[0] == "product", "the same step, but not its limit"

    # The journal: every kind of line reads back, and a batch is measured from it.
    def candidate(*prs: int) -> Candidate:
        return Candidate("b", tuple(Member(n, f"h{n}", f"r{n}") for n in prs), "c" + "".join(map(str, prs)), "t", ("all green",), "p")
    c = candidate(1, 2, 3, 4)
    clean: list[Line] = [batch.Formed(0.0, (1, 2, 3, 4), (9,)), batch.Built(5.0, c), batch.Testing(10.0, c.key, 1), batch.Landing(700.0, c.key, "7"),
                         batch.Landed(710.0, c.key, "m")]
    got = measure(clean, [], lambda c: [(50.0, 650.0)], lambda n: 500.0)
    assert got == Measured((1, 2, 3, 4), 0.0, (710.0,) * 4, serially([500.0] * 4), 710.0, 4 * 584.0, False, 1, 110.0)

    # Time in which the program didn't run (Tim, 28 December). The run took from 50 to 650, the batch from 0 to 710.
    def idle(*spans: tuple[float, float]) -> tuple[float | None, float]:
        m = measure(clean, [Idle(b, a) for a, b in spans], lambda c: [(50.0, 650.0)], lambda n: 500.0)
        assert replace(m, around=got.around, whole=got.whole) == got, "nothing else changes"
        return m.around, m.whole
    assert idle((100.0, 600.0)) == (110.0, 710.0), "a sleep during the run costs nothing, and gives nothing back"
    assert idle((640.0, 700.0)) == (60.0, 660.0), "only what lies after the run"
    assert idle((-500.0, 20.0), (705.0, 900.0)) == (85.0, 685.0), "only what lies within the batch"
    assert idle((660.0, 690.0), (670.0, 700.0), (660.0, 690.0)) == (70.0, 670.0), "what is noted twice counts once"
    assert idle((-1.0, 800.0)) == (0.0, 600.0), "the run itself still counts"
    older, younger = candidate(1, 2), candidate(3)
    split: list[Line] = [*clean[:3], batch.Split(600.0, c.key, "7", "audit"), batch.Built(601.0, older), batch.Testing(602.0, older.key, 1),
                         batch.Landing(1200.0, older.key, "8"), batch.Landed(1210.0, older.key, "m"), batch.Built(1211.0, candidate(3, 4)),
                         batch.Testing(1212.0, candidate(3, 4).key, 1), batch.Split(1800.0, candidate(3, 4).key, "9", "audit"), batch.Built(1801.0, younger),
                         batch.Testing(1802.0, younger.key, 1), batch.Returned(2400.0, 3, "h3", "b", "10", "audit"), batch.Built(2401.0, candidate(4)),
                         batch.Testing(2402.0, candidate(4).key, 1), batch.Landing(3000.0, candidate(4).key, "11"), batch.Landed(3010.0, candidate(4).key, "m")]
    state = batch.fold(split)
    assert state.active is None and not state.pending and state.landed == {1, 2, 4} and state.returned == {(3, "h3")}
    ci = {"c1234": [(10.0, 600.0)], "c12": [(602.0, 1200.0)], "c34": [(1212.0, 1800.0)], "c3": [(1802.0, 2400.0)], "c4": [(2402.0, 3000.0)]}
    assert measure(split, [Idle(1206.0, 600.0)], ci.__getitem__, lambda n: 500.0).whole == 3010.0 - 8.0, "a red batch too: 2 s before the run, 6 after"
    # `main` moved while the first candidate was in test, so it was given up: a sleep during its run delayed nothing either.
    stale: list[Line] = [*clean[:3], batch.Stale(660.0, c.key, "moved"), batch.Built(661.0, older), batch.Testing(662.0, older.key, 1),
                         batch.Landing(1300.0, older.key, "8"), batch.Landed(1310.0, older.key, "m")]
    ran = {"c1234": [(20.0, 300.0), (310.0, 650.0)], "c12": [(670.0, 1290.0)]}
    assert measure(stale, [Idle(600.0, 100.0)], ran.__getitem__, lambda n: 500.0).whole == 1310.0 - 10.0, "only the time between its two attempts"
    assert measure(stale, [Idle(600.0, 100.0)], {**ran, "c1234": []}.__getitem__, lambda n: 500.0).whole == 1310.0 - 500.0, "a test that never began"
    got = measure(split, [], ci.__getitem__, lambda n: 500.0)
    assert got.red and got.tests == 5 and got.seconds == (1210.0, 1210.0, 3010.0) and got.around is None and got.each is None
    assert (got.whole, got.serial) == (3010.0, 4 * 584.0), "the one that went back counts too"
    # The signs of life: a gap is noted by the program that slept, or by the next one.
    with tempfile.TemporaryDirectory() as d:
        now = [1000.0]
        slept = File(Path(d) / "j")
        pulse = Pulse(slept, lambda: now[0])
        for step in (0.0, 5.0, pilot.LATE, pilot.LATE + 1):
            now[0] += step
            pulse.beat()
        assert slept.every() == [Idle(1126.0, 1065.0)] and slept.read() == [], "only a gap longer than LATE; the scheduler doesn't see it"
        now[0] += 900.0
        with Pulse(slept, lambda: now[0]).going():
            assert slept.every()[1:] == [Idle(2026.0, 1126.0)], "a new start notes how long the program was away"
        now[0] += 1.0
        with mock.patch.object(pilot, "BEAT", 0.01), pulse.going():
            until = time.monotonic() + 30
            while float(pulse.path.read_text()) != 2027.0 + 1000.0 and time.monotonic() < until:
                now[0] = 3027.0
                time.sleep(0.01)
        assert slept.every()[2:] == [Idle(3027.0, 2027.0)], "and a sleep while it goes on"
    with tempfile.TemporaryDirectory() as d:
        journal = File(Path(d) / "j")
        others: list[Line | pilot.Ours] = [batch.NotMerged(1.0, "k", "no"), batch.Stale(1.0, "k", "moved"), batch.Halted(1.0, "x"), batch.Resumed(1.0), got, pilot.Noted(1.0, "k"), pilot.Order(1.0, (1, 2), (0.5, 0.7)), Idle(9.0, 1.0)]
        for line in [*split, *others]:
            journal.path.write_text("") if line is split[0] else None
            with journal.path.open("a") as f:
                f.write(encode(line) + "\n")
        assert journal.every() == [*split, *others] and {type(l).__name__ for l in journal.every()} == set(KINDS)

    # A batch in a repository: the exact heads in order, the same commit each time, a conflict named, nothing else changed.
    with tempfile.TemporaryDirectory() as d:
        def git(*a: str) -> str:
            return integrate.git(*a, env=dict(integrate.CANDIDATE_IDENTITY), cwd=d)

        def commit(at: str, **files: str) -> str:
            if at:
                git("checkout", "-q", "--detach", at)
            for name, text in files.items():
                (Path(d) / name).write_text(text)
            git("add", "-A")
            git("commit", "-q", "-m", "c")
            return git("rev-parse", "HEAD")
        git("init", "-q")
        base = commit("", a="1\n", b="1\n")
        x, y, z = commit(base, a="2\n"), commit(base, b="2\n"), commit(base, a="3\n")
        main = commit(base, c="1\n")
        tip = build(main, [(1, x, "one"), (2, y, "two")], d)
        assert isinstance(tip, str) and tip == build(main, [(1, x, "one"), (2, y, "two")], d) != build(main, [(2, y, "two"), (1, x, "one")], d)
        assert git("rev-parse", f"{tip}^2", f"{tip}^1^2", f"{tip}^1^1").split() == [y, x, main] and exactly(main, tip, [x, y], d)
        assert not exactly(main, tip, [x], d) and build(main, [(1, x, "one"), (3, z, "three")], d) == Conflict(3, "a")

    assert got.oldest == 1210.0 - 584.0
    assert ended([got]) is None and "1 batches. It goes on." in report([got])


START: Final = datetime(2026, 12, 25, tzinfo=timezone.utc)


def test_own_scripts() -> None:
    """Which directories scripts/<name>/ are a study's own, so that a change in one may share a landing (I27's rule, step I50)."""
    with tempfile.TemporaryDirectory() as d:
        def git(*a: str) -> str:
            return integrate.git(*a, env=dict(integrate.CANDIDATE_IDENTITY), cwd=d)

        def commit(parent: str | None, files: dict[str, str]) -> str:
            if parent is not None:
                git("checkout", "-q", "--detach", parent)
            for p, text in files.items():
                Path(d, p).parent.mkdir(parents=True, exist_ok=True)
                Path(d, p).write_text(text)
            git("add", "-A")
            git("commit", "-q", "-m", "x")
            return git("rev-parse", "HEAD")
        git("init", "-q")
        start = commit(None, {"Cleap/L.lean": "-- l\n"})

        def own(files: dict[str, str], base: str = start) -> frozenset[str]:
            tip = commit(base, files)
            return pair.own_directories(base, tip, integrate.git("diff", "--name-only", base, tip, cwd=d).splitlines(), cwd=d)
        new: dict[str, str] = {"scripts/x9/run.py": "print()\n"}
        edit: dict[str, str] = {"scripts/x9/run.py": "print(1)\n"}
        there = commit(start, new)
        none: frozenset[str] = frozenset()
        mine = frozenset({"scripts/x9/"})
        for files, base in ((new, start), (edit, there), ({"scripts/x9/data.tsv": "1\n"}, there)):   # a new directory, an edit, more data
            assert own(files, base) == mine
            assert own({**files, "doc/a.md": "scripts/x9/run.py\n"}, base) == mine
            for reader in (".github/workflows/other.yml", "scripts/check-y.sh", "scripts/checks.d/900-y.sh", "agda/scripts/more.sh", "agda/c1/run.py",
                           "lakefile.toml", "flake.nix", "scripts/tool"):
                # `checks.d` is reached because a script names it, as test-checks.sh does.
                named = {**files, "scripts/all.sh": "for f in scripts/checks.d/*.sh; do bash $f; done\n", reader: "run scripts/x9/run.py\n"}
                assert own(named, base) == none, reader
            assert own({**files, "scripts/check-y.sh": 'here=$(dirname "$0"); "$here"/x9/run.py\n'}, base) == none
            assert own({**files, "scripts/check-y.py": 'sys.path.insert(0, str(ROOT / "scripts" / "x9"))\n'}, base) == none
            # Through a directory that is reached, and through one that isn't.
            through: dict[str, str] = {**files, "scripts/y8/go.sh": "scripts/x9/run.py\n"}
            assert own(through, base) == mine | {"scripts/y8/"}
            assert own({**through, "scripts/check-y.sh": "scripts/y8/go.sh\n"}, base) == none
            # A module may read a file of a study when it is compiled. In its comments a study is only cited.
            for text, want in (('include_str "../scripts/x9/data.tsv"', none), ('#eval read "scripts/a/b scripts/x9/c"', none),
                               ("-- written by `scripts/x9/run.py`", mine), ('/- "X9". Written by `scripts/x9/run.py` -/', mine)):
                assert own({**files, "Cleap/M.lean": text + "\n"}, base) == want, text
            # Another word that holds the name.
            assert own({**files, "scripts/check-y.sh": "scripts/x99/run.py; scripts/ax9/run.py; x9-b\n"}, base) == mine
        # A check that reads one file of every study: a new study may bring its own, an edit of one is tested alone.
        by_pattern = commit(there, {"scripts/check-y.sh": "git ls-files 'scripts/*/build.json' | xargs grep -L x\n"})
        assert own({"scripts/x9/build.json": "{}\n"}, by_pattern) == none
        assert own({"scripts/x9/run.py": "print(2)\n"}, by_pattern) == mine
        assert own({"scripts/z7/build.json": "{}\n", "scripts/z7/run.py": ""}, by_pattern) == frozenset({"scripts/z7/"})
        # A script that a check on `main` uses already stays part of the checks.
        assert own({"scripts/x9/run.py": "print(2)\n"}, commit(there, {"scripts/check-y.sh": "scripts/x9/run.py\n"})) == none
        assert own({"scripts/new.py": "", "Cleap/M.lean": ""}) == none


@dataclass
class Pull:
    number: int
    ref: str
    head: str
    title: str
    state: str = "open"
    merge: str | None = None


@dataclass
class Site:
    """GitHub as far as the pilot uses it. `bad`: the changes whose presence turns a run red."""
    bad: frozenset[int] = frozenset()
    lose: int = 0                      # merge requests that are carried out and get no answer
    refusals: int = 0                  # runs whose first attempt fails on a download
    stays: frozenset[int] = frozenset()         # changes that GitHub goes on showing as open after they landed
    pending: frozenset[int] = frozenset()       # changes whose own checks still run
    move: Callable[[], None] | None = None      # done once, just before a run's verdict is asked for
    pulls: dict[int, Pull] = field(default_factory=dict)
    runs: dict[int, tuple[str, int]] = field(default_factory=dict)     # commit and attempt
    merges: list[tuple[int, str]] = field(default_factory=list)

    def git(self, *a: str) -> str:
        return integrate.git(*a, env=dict(integrate.CANDIDATE_IDENTITY))

    def main(self) -> str:
        return self.git("ls-remote", "origin", "refs/heads/main").split()[0]

    def open(self, ref: str, title: str) -> Pull:
        p = Pull(len(self.pulls) + 1, ref, self.git("ls-remote", "origin", f"refs/heads/{ref}").split()[0], title)
        self.pulls[p.number] = p
        return p

    def within(self, commit: str) -> set[int]:
        return {n for n, p in self.pulls.items() if not integrate.is_batch_branch(p.ref) and integrate.ancestor_local(p.head, commit)}

    def green(self, run: int) -> bool:
        commit, attempt = self.runs[run]
        return attempt > (1 if self.refusals and run <= self.refusals else 0) and not self.within(commit) & self.bad

    def show(self, p: Pull) -> dict[str, Any]:
        return {"number": p.number, "title": p.title, "state": p.state, "merged": p.merge is not None, "merge_commit_sha": p.merge,
                "merged_at": None if p.merge is None else "2026-12-25T00:00:00Z",
                "head": {"sha": p.head, "ref": p.ref, "label": f"o:{p.ref}"}}

    def gh(self, args: list[str]) -> Any:
        fields = dict(a.split("=", 1) for a in args if "=" in a and not a.startswith("repos/"))
        path = next(a for a in args if a.startswith("repos/")).removeprefix("repos/o/r/")
        how = args[1] if args[0] == "-X" else "GET"
        if how == "POST" and path == "pulls":
            p = self.open(fields["head"], fields["title"])
            self.runs[len(self.runs) + 1] = (p.head, 1)
            return self.show(p)
        if how == "POST" and (m := re.fullmatch(r"actions/runs/(\d+)/rerun-failed-jobs", path)):
            commit, attempt = self.runs[int(m[1])]
            self.runs[int(m[1])] = (commit, attempt + 1)
            return {}
        if how == "PATCH" and (m := re.fullmatch(r"pulls/(\d+)", path)):
            p = self.pulls[int(m[1])]
            if fields["state"] == "open" and p.state == "closed":
                self.runs[len(self.runs) + 1] = (p.head, 1)            # GitHub runs the checks of a pull request that is opened again
            p.state = fields["state"]
            return {}
        if how == "PUT" and (m := re.fullmatch(r"pulls/(\d+)/merge", path)):
            return self.merge(self.pulls[int(m[1])], fields)
        assert how == "GET", args
        if m := re.fullmatch(r"pulls\?state=all&head=o:(.*)", path):
            return [self.show(p) for p in self.pulls.values() if p.ref == m[1]]
        if m := re.fullmatch(r"pulls/(\d+)", path):
            return self.show(self.pulls[int(m[1])])
        if m := re.fullmatch(r"commits/(\w+)", path):
            self.git("fetch", "-q", "origin", "main")
            return {"parents": [{"sha": s} for s in self.git("rev-parse", f"{m[1]}^@").split()]}
        if m := re.fullmatch(r"actions/runs\?head_sha=(\w+)&event=pull_request&per_page=50", path):
            return {"workflow_runs": [{"id": r, "name": "CI", "run_attempt": n} for r, (c, n) in self.runs.items() if c == m[1]]}
        if m := re.fullmatch(r"actions/runs/(\d+)/attempts/(\d+)", path):
            assert 1 <= int(m[2]) <= self.runs[int(m[1])][1]
            return {"run_started_at": "2026-12-25T00:00:00Z", "updated_at": "2026-12-25T00:10:00Z"}
        if m := re.fullmatch(r"actions/runs/(\d+)", path):
            move, self.move = self.move, None
            if move is not None:
                move()
            return {"status": "completed", "run_attempt": self.runs[int(m[1])][1], "conclusion": "success" if self.green(int(m[1])) else "failure",
                    "run_started_at": "2026-12-25T00:00:00Z", "updated_at": "2026-12-25T00:10:00Z"}
        raise AssertionError(f"not asked for before: {args}")

    def merge(self, p: Pull, fields: dict[str, str]) -> dict[str, str]:
        main = self.main()
        self.git("fetch", "-q", "origin", "main")
        run = max((r for r, (c, _) in self.runs.items() if c == p.head), default=0)
        if p.state != "open" or fields["sha"] != p.head or not integrate.ancestor_local(main, p.head) or not run or not self.green(run):
            raise integrate.ApiError("gh: Required status check \"all green\" is expected. (HTTP 405)")
        tree = self.git("rev-parse", f"{p.head}^{{tree}}")
        new = self.git("commit-tree", tree, "-p", main, "-p", p.head, "-m", f"{fields['commit_title']}\n\n{fields['commit_message']}")
        self.git("push", "-q", "origin", f"{new}:refs/heads/main")
        self.git("fetch", "-q", "origin", "main")
        for q in self.pulls.values():
            if q.state == "open" and q.number not in self.stays and integrate.ancestor_local(q.head, new):
                q.state, q.merge = "closed", new
        self.merges.append((p.number, new))
        if self.lose:
            self.lose -= 1
            raise integrate.ApiError("gh: connection reset")
        return {"sha": new}

    def said(self, head: str) -> tuple[bool, str | None]:
        return (False, None) if any(self.pulls[n].head == head for n in self.pending) else (True, "success")

    def jobs(self, path: str, key: str) -> list[Any]:
        run = int(path.split("/")[-2])
        return [{"id": run, "name": "build", "conclusion": "failure", "steps": [{"name": "Build", "conclusion": "failure"}]}]

    def log(self, repo: str, job: int) -> str:
        return "error: no" if self.within(self.runs[job][0]) & self.bad else \
            "x curl: (22) The requested URL returned error: 503\nx ##[error]Process completed with exit code 22.\n"


class Line_(integrate.Queue):
    """The queue with its look at GitHub replaced: every open change is ready, the lower number the older."""
    site: Site
    alone: list[int]
    anew: dict[int, datetime]          # changes that became ready again, and when
    dark: int                          # after a landing, so often a change can't be read
    unready: frozenset[int]            # after a landing, changes that aren't ready any more
    refuse: int                        # that many records aren't taken, once something has landed
    doubt: set[int]                    # changes that aren't confirmed the next time, once a batch is in test

    def look(self) -> list[record.Waiting]:
        integrate.git("fetch", "-q", "origin", "main")
        out = []
        for n, p in self.site.pulls.items():
            if p.state == "open" and not integrate.is_batch_branch(p.ref):
                self.seen.setdefault(n, integrate.Seen(p.head, None, (), ())).head = p.head
                hidden = bool(self.site.merges) and (n in self.unready or self.dark > 0)
                out.append(record.Waiting(n, None) if hidden else record.Waiting(n, self.anew.get(n, START + timedelta(minutes=n)), 0, integrate.blocker_text(self.blocked[n]) if n in self.blocked else None,
                                                                                      integrate.is_docs_only(integrate.change_files(self.site.main(), p.head))))
        return out

    def look_at(self, number: int, head: str) -> integrate.Seen:
        if self.dark:
            self.dark -= 1
            raise integrate.ApiError("503")
        at = START + timedelta(minutes=number)
        s = self.seen[number] = integrate.Seen(head, number, (), ())
        s.ready = record.Ready(at, at, head, head, "", at, at, (), "same head") if number not in self.unready else None
        return s

    def confirmed(self, number: int) -> bool:
        lost = number in self.doubt and bool(self.site.runs)
        if lost:
            self.site.pulls[number].title += ", said better"
        self.doubt -= {number} if lost else set()
        return not lost

    def write(self, number: int, comment: int | None, events: tuple[record.Event, ...]) -> int:
        if self.site.merges and self.refuse > 0:
            self.refuse -= 1
            raise integrate.ApiError("503")
        return number


@contextlib.contextmanager
def world(site: Site, changes: dict[int, str]) -> Iterator[tuple[Line_, File]]:
    """`changes`: for each pull request, the file that it adds."""
    with tempfile.TemporaryDirectory() as d, contextlib.chdir(d):
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", "o.git"], check=True)
        subprocess.run(["git", "clone", "-q", "o.git", "w"], check=True, capture_output=True)
        os.chdir("w")
        for f in (pilot.files_of, pilot.rebuilt, pilot.why_alone, pilot.why_apart):
            f.cache_clear()

        def commit(path: str, text: str, message: str = "c") -> None:
            Path(path).parent.mkdir(parents=True, exist_ok=True)
            Path(path).write_text(text)
            site.git("add", "-A")
            site.git("commit", "-q", "-m", message)
        commit("first.md", "x\n")
        commit(".github/workflows/ci.yml", "x\n")
        site.git("push", "-q", "origin", "HEAD:refs/heads/main")
        site.git("fetch", "-q", "origin")
        for n, path in changes.items():
            site.git("checkout", "-q", "--detach", "origin/main")
            commit(path, "added\n", f"change {n}")       # two that add the same file merge, and still share no batch
            site.git("push", "-q", "origin", f"HEAD:refs/heads/c{n}")
            assert site.open(f"c{n}", f"change {n}").number == n
        q = Line_("o/r", poll=0.0)
        q.site, q.alone, q.doubt, q.refuse, q.anew = site, [], set(), 0, {}
        q.dark, q.unready = 0, frozenset()

        def integrate_one(q_: integrate.Queue, number: int) -> tuple[integrate.Outcome, str]:
            q.alone.append(number)
            p = site.pulls[number]
            tip = build(site.main(), [(number, p.head, p.title)])
            assert isinstance(tip, str)
            site.git("push", "-q", "origin", f"{tip}:refs/heads/main")
            p.state, p.merge = "closed", tip
            return "landed", tip
        with mock.patch.multiple(integrate, gh=site.gh, main_sha=lambda repo: site.main(), gh_pages_of=site.jobs, integrate=integrate_one,
                                 gh_pages=lambda path: [site.show(p) for p in site.pulls.values() if p.state == "open"],
                                 newest_ci_run=lambda repo, head: max((r for r, (c, _) in site.runs.items() if c == head), default=1),
                                 checks_on=lambda repo, sha: (integrate.Check("all green", *site.said(sha)),),
                                 frozen_head=lambda repo, n: site.pulls[n].head, main_states=lambda repo: []), \
                mock.patch.object(pilot, "main_checks_log", site.log):
            yield q, File(Path(d) / "journal")


class Crash(BaseException):
    pass


def crash_when(now: Callable[[], bool], really: Callable[..., Any]) -> Callable[..., Any]:
    def f(*a: Any) -> Any:
        if now():
            raise Crash
        return really(*a)
    return f


def crash_at(attempt: int, really: Callable[[GitHub, Candidate, int], None]) -> Callable[[GitHub, Candidate, int], None]:
    def test(self: GitHub, candidate: Candidate, n: int) -> None:
        if n == attempt:
            raise Crash
        really(self, candidate, n)
    return test


def go(q: Line_, journal: File, prs: Sequence[int]) -> tuple[int, str]:
    err = io.StringIO()
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
        return pilot.run(q, prs, journal), err.getvalue()


def agda(*ns: int) -> dict[int, str]:
    return {n: f"agda/clients/T/M{n}.agda" for n in ns}


def tested(journal: File) -> list[tuple[int, ...]]:
    return [l.candidate.prs for l in journal.read() if isinstance(l, batch.Built)]


EIGHT: Final = tuple(range(1, 9))


def test_landings() -> None:
    # Ten ready: eight together, and then the two that are left.
    site = Site()
    with world(site, agda(*range(1, 11))) as (q, journal):
        assert go(q, journal, range(1, 11)) == (0, "")
        assert tested(journal) == [EIGHT, (9, 10)] and not q.alone and len(site.merges) == 2
        _, landed = site.merges[0]
        assert all(site.pulls[n].merge == landed for n in EIGHT), "each shows as merged"
        site.git("fetch", "-q", "origin", "main")
        first = site.git("log", "--first-parent", "--format=%H", landed).split()
        assert len(first) == 3, "main moved once"
        history = main_checks.history_of(landed, first[1])
        assert history[-1].members == EIGHT and history[-1].code and len(history) == 2 and history[0].members == ()
        said = message([Member(n, site.pulls[n].head, "") for n in (1, 2)])
        assert main_checks.members_of(landed, said) == (1, 2) and main_checks.members_of(landed, "Fix a thing") == ()
        assert main_checks.members_of(landed, said.replace("1@", "7@")) == (2,), "another number"
        assert main_checks.members_of(landed, said.replace(site.pulls[1].head, first[1])) == (2,), "another head"
        assert [type(e).__name__ for e in q.seen[2].events] == ["Selected", "Landed"]
        assert [(m.prs, m.red, m.tests) for m in pilot.measured(journal)] == [(EIGHT, False, 1), ((9, 10), False, 1)]
        assert all(m.around is not None for m in pilot.measured(journal))

    # The machine sleeps after the landing, and the loop wakes before the thread that gives the signs of life.
    site = Site()
    with world(site, agda(1, 2)) as (q, journal):
        def beat_late(p: Pulse) -> None:
            if site.merges and not any(isinstance(l, Idle) for l in journal.every()):
                p.path.write_text(repr(time.time() - 900.0))
            on_time(p)
        on_time = Pulse.beat
        with mock.patch.object(Pulse, "beat", beat_late):
            assert go(q, journal, [1, 2]) == (0, "")
        kinds = [type(l).__name__ for l in journal.every() if isinstance(l, (Idle, Measured))]
        assert kinds == ["Idle", "Measured"], "noted before the batch is measured"

    # One of two fails: the other lands, by itself, and the first goes back.
    site = Site(bad=frozenset({1}))
    with world(site, agda(1, 2)) as (q, journal):
        code, err = go(q, journal, [1, 2])
        assert code == 1 and "[1]" in err and tested(journal) == [(1, 2), (1,), (2,)], (err, tested(journal))
        assert site.pulls[2].merge and not site.pulls[1].merge and pilot.measured(journal)[0].red

    # The third fails: the older half lands, then it goes back alone, and the fourth lands on what then is main.
    site = Site(bad=frozenset({3}))
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        code, err = go(q, journal, [1, 2, 3, 4])
        assert code == 1 and "[3]" in err, err
        assert tested(journal) == [(1, 2, 3, 4), (1, 2), (3, 4), (3,), (4,)]
        assert {n for n, p in site.pulls.items() if p.merge and n <= 4} == {1, 2, 4}
        assert not [p for p in site.pulls.values() if p.state == "open" and integrate.is_batch_branch(p.ref)], "what was given up is closed"
        # A branch whose name only begins like a batch's is somebody's own: it stays open (PR 655 didn't).
        site.git("push", "-q", "origin", "HEAD:refs/heads/claude/batch-of-two")
        own = site.open("claude/batch-of-two", "a change")
        pilot.GitHub(q).tidy()
        assert own.state == "open"
        own.state = "closed"
        [m] = pilot.measured(journal)
        assert m.red and m.tests == 5
        assert go(q, journal, [3])[0] == 1 and len(tested(journal)) == 5, "a restart doesn't try the same head again"

    # A refused download is tried once more, on the same commit.
    site = Site(refusals=1)
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        assert go(q, journal, [1, 2, 3, 4]) == (0, "") and tested(journal) == [(1, 2, 3, 4)] and site.runs[1][1] == 2
        assert not pilot.measured(journal)[0].red, "an outside failure isn't a red batch"

    # The retry is announced, and the process ends before it is asked for. A restart asks for it.
    site = Site(refusals=1)
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        with mock.patch.object(GitHub, "test", crash_at(2, GitHub.test)), contextlib.suppress(Crash):
            go(q, journal, [1, 2, 3, 4])
        assert batch.fold(journal.read()).active is not None and site.runs[1][1] == 1
        assert go(q, journal, [1, 2, 3, 4]) == (0, "") and site.runs[1][1] == 2 and len(site.merges) == 1

    # A member stays open after the landing: it isn't success, though nothing else is left.
    site = Site(stays=frozenset({2}))
    with world(site, agda(1, 2, 3, 4)) as (q, journal), mock.patch.object(batch, "RECONCILE", 0.0):
        code, err = go(q, journal, [1, 2, 3, 4])
        assert code == 1 and "#2 landed, and GitHub doesn't show it" in err, err

    # The process ends between a landing and its notes. A restart writes them once, so that nobody is passed twice.
    for at in ("look", "note"):
        site = Site()
        with world(site, agda(*range(1, 14))) as (q, journal):
            with mock.patch.object(Line_, at, crash_when(lambda: bool(site.merges), getattr(Line_, at))), contextlib.suppress(Crash):
                go(q, journal, [1, *range(3, 14)])
            assert len(site.merges) == 1 and not record.overtakes_of(q.seen[2].events)
            go(q, journal, [1, *range(3, 14)])
            assert tested(journal) == [(1, *range(3, 10))] and len(record.overtakes_of(q.seen[2].events)) == 1
            assert [sum(isinstance(e, record.Landed) for e in q.seen[n].events) for n in (1, *range(3, 10))] == [1] * 8

    # GitHub doesn't take the records for a while: the landing is noted only when they stand.
    site = Site()
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        q.refuse = 1000
        code, err = go(q, journal, [1, 2, 3, 4])
        assert code == 1 and "aren't written" in err and not any(isinstance(l, pilot.Noted) for l in journal.every()), err
        q.refuse = 0
        assert go(q, journal, [1, 2, 3, 4]) == (0, "") and any(isinstance(l, pilot.Noted) for l in journal.every())
        assert [(len(q.seen[n].events), q.seen[n].saved == q.seen[n].events) for n in (1, 2, 3, 4)] == [(2, True)] * 4

    # Three changes that are to be tested alone land so. The process ends after the first, and a restart asks only for the others.
    site = Site()
    with world(site, {n: f"Audit/X{n}.lean" for n in (1, 2, 3)}) as (q, journal):
        with mock.patch.object(Line_, "look", crash_when(lambda: q.alone == [1], Line_.look)), contextlib.suppress(Crash):
            go(q, journal, [1, 2, 3])
        assert q.alone == [1] and go(q, journal, [1, 2, 3]) == (0, "") and q.alone == [1, 2, 3]

    # Documents land before the older changes, between two tests: the group stays whole, and nobody was overtaken.
    site = Site()
    with world(site, {**agda(1, 2, 3, 4), 5: "doc/plan.md", 6: "doc/other.md"}) as (q, journal):
        assert go(q, journal, range(1, 7)) == (0, "") and q.alone == [5, 6] and tested(journal) == [(1, 2, 3, 4)]
        assert not any(isinstance(e, (record.Overtaken, record.OvertakeCost)) for n in range(1, 5) for e in q.seen[n].events)

    # A refresh kept its readiness, and its own checks still run: it is no member yet.
    site = Site(pending=frozenset({2}))
    with world(site, agda(1, 2, 3, 4, 5)) as (q, journal):
        with mock.patch.object(Line_, "look", crash_when(lambda: bool(site.merges), Line_.look)), contextlib.suppress(Crash):
            go(q, journal, [1, 2, 3, 4, 5])
        assert tested(journal) == [(1, 3, 4, 5)]
    site = Site(pending=frozenset({2}))
    with world(site, agda(*range(1, 18))) as (q, journal):
        assert go(q, journal, range(1, 18)) == (0, "") and tested(journal) == [(1, *range(3, 10)), tuple(range(10, 18))]
        assert q.alone == [2] and len(record.overtakes_of(q.seen[2].events)) == 1, "one batch may go ahead of it, on record"

    # A change was returned twice, with a new head between. The one it has now is what counts, whatever the order.
    for heads in itertools.permutations(("old", "older", "now")):
        site = Site()
        with world(site, agda(1, 2)) as (q, journal):
            back = tuple((1, site.pulls[1].head if h == "now" else h) for h in heads)
            q.left, q.by_age = [1, 2], True
            s = replace(batch.State(), returned=back)      # type: ignore[arg-type]
            assert pilot.next_one(q, pilot.GitHub(q), s, journal, PARAMS, 0.0) is None and q.alone == [2]

    # The youngest fails. What landed goes ahead of nobody, so nobody was overtaken.
    site = Site(bad=frozenset({5}))
    with world(site, agda(1, 2, 3, 4, 5)) as (q, journal):
        assert go(q, journal, [1, 2, 3, 5])[0] in (0, 1) and 4 in next(l.passed for l in journal.read() if isinstance(l, batch.Formed))
        assert all(site.pulls[n].merge for n in (1, 2, 3)) and not record.overtakes_of(q.seen[4].events)

    # Failures of single looks, with landings between them, don't add up.
    site = Site()
    with world(site, agda(*range(1, 7))) as (q, journal):
        failed: set[int] = set()

        def look(q_: Line_) -> list[record.Waiting]:
            if len(q_.alone) not in failed:
                failed.add(len(q_.alone))
                raise integrate.ApiError("503")
            return really(q_)
        really = Line_.look
        with mock.patch.object(Line_, "look", look), mock.patch.object(pilot, "enough", lambda *_: False):
            assert go(q, journal, range(1, 7)) == (0, "") and q.alone == [1, 2, 3, 4, 5, 6]

    # The Agda audit's own programs go alone, and a step's list of modules doesn't.
    site = Site()
    with world(site, {1: "agda/caf3/gate.py", 2: "agda/caf3/inventory/X1.tsv"}):
        assert pilot.why_alone(site.main(), site.pulls[1].head) == "the Agda audit's own programs"
        assert pilot.why_alone(site.main(), site.pulls[2].head) is None

    # A member isn't confirmed for one look: the batch is given up, and the same one is made again.
    site = Site()
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        q.doubt = {2}
        assert go(q, journal, [1, 2, 3, 4]) == (0, ""), journal.every()
        assert len(site.merges) == 1 and any(isinstance(l, batch.Stale) for l in journal.read())
        assert len({l.candidate.commit for l in journal.read() if isinstance(l, batch.Built)}) == 1, "a new title changes no commit"

    # An older ready change that this run may not land is passed once, on record; the second time there is no batch. If it is older
    # than every member there is none either: `choose` weighs that overtake.
    site = Site()
    with world(site, agda(1, 2, 3, 4, 5)) as (q, journal):
        assert go(q, journal, [1, 3, 4, 5]) == (0, "") and tested(journal) == [(1, 3, 4, 5)]
        assert [type(e).__name__ for e in q.seen[2].events] == ["OvertakeCost", "Overtaken"]
    # It becomes ready anew while the batch is in test: that wait began after the batch was formed.
    site = Site()
    with world(site, agda(1, 2, 3, 4, 5)) as (q, journal):
        site.move = lambda: q.anew.update({2: START + timedelta(hours=1)})
        assert go(q, journal, [1, 3, 4, 5]) == (0, "") and tested(journal) == [(1, 3, 4, 5)]
        assert not record.overtakes_of(q.seen[2].events)
    # Right after the landing the change can't be read: it is asked again, and the overtake isn't lost. If it was read, and isn't
    # ready any more, there is none.
    for dark, unready, overtakes in ((2, frozenset[int](), 1), (0, frozenset({2}), 0)):
        site = Site()
        with world(site, agda(1, 2, 3, 4, 5)) as (q, journal):
            q.dark, q.unready = dark, unready
            assert go(q, journal, [1, 3, 4, 5]) == (0, "") and tested(journal) == [(1, 3, 4, 5)] and q.dark == 0
            assert len(record.overtakes_of(q.seen[2].events)) == overtakes
    for before, mine in (((record.Overtaken(START, 9, None),), [1, 3, 4, 5]), ((), [2, 3, 4, 5])):
        site = Site()
        with world(site, agda(1, 2, 3, 4, 5)) as (q, journal):
            q.seen[2 if before else 1] = integrate.Seen(site.pulls[2 if before else 1].head, None, before, ())
            go(q, journal, mine)
            assert not tested(journal), "it is left to Queue.choose"

    # The answer to the merge request is lost: it is looked up, and not asked for again.
    site = Site(lose=1)
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        assert go(q, journal, [1, 2, 3, 4]) == (0, "") and len(site.merges) == 1
        assert [type(l).__name__ for l in journal.read()][-2:] == ["Landing", "Landed"]

    # main moves under the batch: it is given up and built again on the new main.
    site = Site()
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        def move() -> None:
            site.git("checkout", "-q", "--detach", "origin/main")
            Path("doc").mkdir()
            Path("doc/plan.md").write_text("plan\n")
            site.git("add", "-A")
            site.git("commit", "-q", "-m", "a plan merged by hand")
            site.git("push", "-q", "origin", "HEAD:refs/heads/main")
        site.move = move
        assert go(q, journal, [1, 2, 3, 4]) == (0, "") and tested(journal) == [(1, 2, 3, 4)] * 2 and len(site.merges) == 1
        assert Path("doc/plan.md").exists() and site.git("show", f"{site.main()}:doc/plan.md") == "plan"

    # Lean and Agda stay apart; so do two changes of one file. A change of the audit goes alone, and first when it is the oldest.
    mixed = {1: "Audit/X.lean", 2: "agda/clients/T/A.agda", 3: "scripts/zz/a.py", 4: "agda/clients/T/B.agda", 5: "agda/clients/T/A.agda", 6: "scripts/yy/b.py"}
    site = Site()
    with world(site, mixed) as (q, journal):
        got = go(q, journal, list(mixed))
        assert got == (0, ""), got
        assert q.alone == [1, 5] and tested(journal) == [(2, 4), (3, 6)], (q.alone, tested(journal))
        overtaken = [n for n in mixed if any(isinstance(e, record.Overtaken) for e in q.seen[n].events)]
        assert [type(e).__name__ for e in q.seen[3].events][:2] == ["OvertakeCost", "Overtaken"]
        assert overtaken == [3, 5], "written in the record of each older change that was passed"

    # An older change that was passed once already isn't passed again.
    site = Site()
    with world(site, mixed) as (q, journal):
        q.seen[3] = integrate.Seen(site.pulls[3].head, None, (record.Overtaken(START, 9, None),), ())
        got = go(q, journal, list(mixed))
        assert (got, tested(journal), q.alone) == ((0, ""), [(3, 6)], [1, 2, 4, 5]), (got, tested(journal), q.alone)
        # 4 and 5 were left, and fit, but for this: 5 adds the file that 2 had added, with the same text.
        assert pilot.why_alone(integrate.git("rev-parse", "origin/main~1"), site.pulls[5].head) == "a part of it is on main already"

    # Red main and a second red batch.
    site = Site()
    with world(site, agda(1, 2, 3, 4)) as (q, journal):
        with mock.patch.object(main_checks, "red_text", lambda states: "main is red"):
            assert go(q, journal, [1, 2, 3, 4])[0] == 1 and not journal.every() and not q.alone
        for _ in range(2):
            journal.write(Measured((8, 9), 0.0, (), (), 1.0, 2.0, True, 3, None))
        assert go(q, journal, [1, 2, 3, 4]) == (0, "") and not tested(journal) and q.alone == [1, 2, 3, 4], "no more batches"


if __name__ == "__main__":
    test_pure()
    test_own_scripts()
    test_landings()
    print("test_batch_pilot: passed")
