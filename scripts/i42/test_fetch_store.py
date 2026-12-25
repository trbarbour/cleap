#!/usr/bin/env python3
"""Step I42: tests of fetch_store.py, on a clock of their own and then with real processes. No network. About 15 s.

1. The cases of action_replay.py, as `fetch` meets them, with the clock's seconds: scripts/i42/proposal.tsv.
2. 20,000 random sequences: the bounds hold, and the file is there exactly when it is whole.
3. A stand-in for `gh` on the path: a child that hangs or crawls is killed, and nothing of it is left.
4. How the queue's own scripts read a job that its limit stopped, and one whose step failed.
"""
from __future__ import annotations

import hashlib
import os
import random
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Final
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import batch_pilot
import fetch_store
import main_checks
from fetch_store import BUDGET_S, DEADLINE_S, PAUSES_S, Get, Outcome, Try, fetch, from_github
from action_replay import CASES, SIZE, STORE

HERE: Final = Path(__file__).resolve().parent
OVERHEAD_S: Final = 1.0         # `gh` starting, twice


class Clock:
    now = 0.0

    def __call__(self) -> float:
        return self.now

    def sleep(self, s: float) -> None:
        self.now += s


def server(attempts: tuple[dict[str, Any], ...], clock: Clock) -> Get:
    """What `get` returns for the server of clocked.mjs, by the clock."""
    served = 0

    def get(part: Path, limit: float) -> Outcome:
        nonlocal served
        a = attempts[min(served, len(attempts) - 1)]
        served += 1
        if a["do"] == "refuse":
            clock.now += min(OVERHEAD_S, limit)
            return "refused"
        if a["do"] == "mute":
            clock.now += limit
            return "overdue"
        sizes, gap = a.get("sizes", [SIZE]), float(a.get("gap", 0))
        come = [n for i, n in enumerate(sizes) if OVERHEAD_S + i * gap <= limit]
        body = (b"y" if a.get("corrupt") else b"x") * sum(come)
        part.write_bytes(body)
        if len(come) < len(sizes) or a.get("then") == "silence":
            clock.now += limit
            return "overdue"
        clock.now += OVERHEAD_S + max(0, len(sizes) - 1) * gap
        if a.get("then") == "cut" or (len(body) < SIZE and not a.get("unsized")):
            return "broke off"
        return "whole" if body == STORE else "wrong bytes"
    return get


def check(tries: list[Try], to: Path, seconds: float) -> None:
    assert seconds <= BUDGET_S and 1 <= len(tries) <= len(PAUSES_S) + 1
    assert all(t.seconds <= DEADLINE_S for t in tries) and all(t.outcome != "whole" for t in tries[:-1])
    assert to.exists() == (tries[-1].outcome == "whole")
    assert not to.exists() or to.read_bytes() == STORE
    assert [p for p in to.parent.iterdir() if p != to] == [], "something was left behind"


def modelled(d: Path) -> None:
    rows = ["case\tend\tseconds\ttries\toutcomes"]
    for c in CASES:
        clock, to = Clock(), d / "store"
        to.write_bytes(b"an older file")
        tries = fetch(server(c.attempts, clock), to, clock, clock.sleep)
        check(tries, to, clock.now)
        assert (tries[-1].outcome == "whole") >= (c.end == "passed"), c.name      # nothing that arrives today is lost
        rows.append(f"{c.name}\t{'passed' if to.exists() else 'failed'}\t{clock.now:.0f}\t{len(tries)}\t{', '.join(t.outcome for t in tries)}")
    (HERE / "proposal.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    print("\n".join(rows))
    rng, kinds = random.Random(42), [a for c in CASES for a in c.attempts]
    longest = 0.0
    for _ in range(20_000):
        clock, to = Clock(), d / "store"
        sequence = tuple({**a, "gap": rng.uniform(0, 60)} if "sizes" in a else a for a in rng.choices(kinds, k=rng.randint(1, 6)))
        tries = fetch(server(sequence, clock), to, clock, clock.sleep)
        check(tries, to, clock.now)
        longest = max(longest, clock.now)
    print(f"20,000 random sequences: at most {longest:.0f} s")


# As `gh api`: the list of artifacts, then the file, by the words in the file `plan`, one for each download.
GH: Final = """#!%s
import json, os, sys, time
d = os.path.dirname(os.path.abspath(__file__))
out = sys.stdout.buffer
if "/runs/7/artifacts?" in sys.argv[2]:
    print(json.dumps({"artifacts": [{"id": 1, "name": "store", "digest": "sha256:old"}, {"id": 2, "name": "store", "digest": "sha256:%s"}]})); sys.exit()
assert sys.argv[2] == "repos/o/r/actions/artifacts/2/zip", sys.argv
open(d + "/pids", "a").write(f"{os.getpid()}\\n")
words = open(d + "/plan").read().split()
open(d + "/plan", "w").write(" ".join(words[1:] or words))
w = words[0]
if w == "refuse": sys.exit("gh: Service Unavailable (HTTP 503)")
if w == "silent": time.sleep(60)
if w == "crawl":
    while True: out.write(b"x"); out.flush(); time.sleep(0.05)
out.write({"cut": b"x" * 500, "wrong": b"y" * 1000}.get(w, b"x" * 1000)); out.flush()
sys.exit(w == "cut")
"""


def real(d: Path) -> None:
    (d / "gh").write_text(GH % (sys.executable, hashlib.sha256(STORE).hexdigest()), encoding="utf-8")
    (d / "gh").chmod(0o755)
    want: dict[str, tuple[Outcome, ...]] = {
        "ok": ("whole",), "refuse ok": ("refused", "whole"), "silent ok": ("overdue", "whole"), "crawl ok": ("overdue", "whole"),
        "cut ok": ("broke off", "whole"), "wrong ok": ("wrong bytes", "whole"), "refuse": ("refused",) * 5, "crawl": ("overdue",) * 3}
    with mock.patch.dict(os.environ, {"PATH": f"{d}:{os.environ['PATH']}"}), \
            mock.patch.multiple(fetch_store, DEADLINE_S=1.0, BUDGET_S=3.3, PAUSES_S=(0.1,) * 4):
        for plan, outcomes in want.items():
            (d / "plan").write_text(plan, encoding="utf-8")
            to = d / "in" / "store"
            to.parent.mkdir(exist_ok=True)
            began = time.monotonic()
            tries = fetch(from_github("o/r", 7, "store"), to)
            took = time.monotonic() - began
            got = tuple(t.outcome for t in tries)
            assert got[:len(outcomes)] == outcomes and set(got) == set(outcomes), (plan, tries)
            assert took < 4.5, (plan, took)
            assert to.exists() == (got[-1] == "whole") and len(list(to.parent.iterdir())) == to.exists()
            if plan == "crawl ok":
                assert 0 < tries[0].size < SIZE
    for pid in (d / "pids").read_text().split():
        assert subprocess.run(["ps", "-p", pid], stdout=subprocess.DEVNULL, check=False).returncode == 1, f"child {pid} is still there"
    print(f"real processes: {len(want)} plans, no child left")


def surfacing() -> None:
    began = datetime(2026, 12, 25, 15, 8, tzinfo=timezone.utc)       # the run of the landing of PR 635
    landed = main_checks.Landed("65ad742e".ljust(40, "0"), began, 635, True)

    def state(conclusion: str) -> main_checks.Followed:
        return main_checks.follow([landed], [main_checks.Attempt(1, 1, landed.commit, began, conclusion)], ())[0]
    stopped, failed = state("cancelled"), state("failure")
    assert (stopped.state, failed.state) == ("pending", "red")
    assert main_checks.red_text([stopped]) is None and main_checks.red_text([failed]) is not None
    age = main_checks.pending([stopped], began + timedelta(minutes=36))[0][1]
    assert age <= main_checks.OVERDUE, "36 minutes after the start, when the job had ended, nothing was overdue yet"
    # In a batch: a store that didn't come would be taken for a fault of the changes, unless the pilot learns its line.
    done = batch_pilot.Job("self-test (a)", "failure", "Run ./.github/actions/restore-build",
                           "##[error]The action 'Run ./.github/actions/restore-build' has timed out after 5 minutes.")
    assert batch_pilot.why_red([batch_pilot.Job("self-test (a)", "cancelled", None)])[0] == "cancelled"
    assert batch_pilot.why_red([done])[0] == "product"
    print("the queue: a stopped job is no verdict, a failed step is red, and the pilot blames the change")


def main() -> int:
    surfacing()
    with tempfile.TemporaryDirectory() as d:
        modelled(Path(d))
    with tempfile.TemporaryDirectory() as d:
        real(Path(d))
    return 0


if __name__ == "__main__":
    sys.exit(main())
