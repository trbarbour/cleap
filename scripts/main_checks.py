#!/usr/bin/env python3
"""`main`'s own check, followed for each landed commit (step I12.1, doc/TASK-I12.md L1 to L4; doc/CHECKS.md rule 5).

Since CB3 a landing may rest on an early build; `main`'s own run on the landed commit compiles it again, apart from any
early build. So that run's verdict is wanted for every landing, not only the newest: a newer commit's green run may have
taken from `main`'s cache what an older commit's run failed on.

The state of a landed commit is computed from GitHub's record of its push runs of ci.yml each time, and stored nowhere:
  - *verified*: the last of its runs that reached a verdict succeeded;
  - *red*: that run failed. A rerun that is still going, or was cancelled, doesn't end red: only a later success of this
    commit does, or a resolution (below);
  - *pending*: no run has reached a verdict. A cancelled run has none.
  - *resolved*: red, with a resolution in force.
A commit that changed documentation only is listed only when it is red.

A resolution is a file `doc/integration/red/<commit>.txt`, the commit's full hash as its name, of three lines:

    commit: <the full hash again>
    cause: <what was wrong>
    fixed by: <the number of the pull request that mended it>

It is in force when it is on `main` and that pull request landed after the commit, or when that very pull request brings
it and is the one being landed: otherwise the queue, which red stops, could never land the repair.

Usage:
    scripts/main_checks.py [--repo OWNER/NAME] [--since COMMIT]
    scripts/main_checks.py --self-test

Prints the commits since COMMIT (default: `START`) with their states, and the newest commit before which everything is
settled (verified or resolved). Exit 1 when a commit is red. Needs `gh` and a clone.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Final, Literal

import change_routes   # which paths are code (CA0)

State = Literal["verified", "pending", "red", "resolved"]

WORKFLOW: Final = "ci.yml"
# The first landing that is followed: from here on, `main`'s first-parent history holds each landing. Before it one run
# was red (e2be074a7f, 18 December) and two were cancelled; each has green runs of newer commits after it.
START: Final = "060622a9517e7d0d774cca5688344e586394012b"
OVERDUE: Final = timedelta(hours=1)
RESOLUTIONS: Final = "doc/integration/red"
FAILED: Final = frozenset({"failure", "timed_out", "startup_failure", "action_required"})


@dataclass(frozen=True)
class Attempt:
    """One attempt of one push run of ci.yml on a commit of `main`."""
    run: int
    number: int
    commit: str
    started: datetime
    conclusion: str | None      # None: still going


@dataclass(frozen=True)
class Landed:
    """A commit of `main`'s first-parent history."""
    commit: str
    at: datetime
    pr: int | None
    code: bool                  # it changed something other than documentation
    members: tuple[int, ...] = ()   # the changes that landed together in it, if it is a batch (scripts/batch_pilot.py)


@dataclass(frozen=True)
class Resolution:
    commit: str
    cause: str
    fixed_by: int


@dataclass(frozen=True)
class Followed:
    landed: Landed
    state: State
    run: int | None = None      # the run that gave the verdict, or the newest one
    note: str = ""              # the resolution's cause and repair, or why one is not in force


class ResolutionError(ValueError):
    pass


def parse_resolution(name: str, text: str) -> Resolution:
    """Strict: the three lines, in their order, and the file's name is the commit it names."""
    m = re.fullmatch(r"commit: ([0-9a-f]{40})\ncause: (\S.*)\nfixed by: (\d+)\n?", text)
    if m is None:
        raise ResolutionError(f"{name}: not the three lines `commit:`, `cause:` and `fixed by:`")
    if name != f"{m.group(1)}.txt":
        raise ResolutionError(f"{name} names another commit, {m.group(1)[:10]}")
    return Resolution(m.group(1), m.group(2), int(m.group(3)))


def verdict(attempts: Iterable[Attempt]) -> tuple[Literal["verified", "pending", "red"], int | None]:
    """L1, L2: by the last attempt that reached a verdict, in the order they started."""
    ordered = sorted(attempts, key=lambda a: (a.started, a.run, a.number))
    for a in reversed(ordered):
        if a.conclusion == "success":
            return "verified", a.run
        if a.conclusion in FAILED:
            return "red", a.run
    return "pending", ordered[-1].run if ordered else None


def resolved(r: Resolution, history: Sequence[Landed], landing: int | None) -> str | None:
    """None when the resolution is in force; else why not. `history`: oldest first. `landing`: the pull request that
    brings the resolution, when it isn't on `main` yet."""
    where = next((i for i, c in enumerate(history) if c.commit == r.commit), None)
    if where is None:
        return "it names a commit that is not followed"
    if landing is not None:
        return None if landing == r.fixed_by else f"PR {landing} brings it, but it names PR {r.fixed_by}"
    return None if any(r.fixed_by in (c.pr, *c.members) for c in history[where + 1:]) else f"PR {r.fixed_by} has not landed after it"


def follow(history: Sequence[Landed], attempts: Iterable[Attempt], recorded: Iterable[Resolution],
           offered: Iterable[Resolution] = (), landing: int | None = None) -> list[Followed]:
    """The state of each landed commit, oldest first (documentation-only ones when red). `recorded`: the resolutions on
    `main`; `offered`: those that the pull request `landing` adds."""
    by_commit: dict[str, list[Attempt]] = {}
    for a in attempts:
        by_commit.setdefault(a.commit, []).append(a)
    said: dict[str, list[tuple[Resolution, int | None]]] = {}
    for r in recorded:
        said.setdefault(r.commit, []).append((r, None))
    for r in offered:
        said.setdefault(r.commit, []).append((r, landing))
    out: list[Followed] = []
    for c in history:
        state, run = verdict(by_commit.get(c.commit, ()))
        if state != "red":
            if c.code:
                out.append(Followed(c, state, run))
            continue
        faults: list[str] = []
        for r, pr in said.get(c.commit, []):
            why = resolved(r, history, pr)
            if why is None:
                out.append(Followed(c, "resolved", run, f"{r.cause} (mended by PR {r.fixed_by})"))
                break
            faults.append(why)
        else:
            out.append(Followed(c, "red", run, "; ".join(faults)))
    return out


def settled_before(states: Sequence[Followed]) -> Landed | None:
    """L4: the newest followed commit up to which everything is verified or resolved; None when the first is not."""
    last: Landed | None = None
    for f in states:
        if f.state not in ("verified", "resolved"):
            break
        last = f.landed
    return last


def red_text(states: Iterable[Followed]) -> str | None:
    """L3: what stops the queue."""
    red = [f for f in states if f.state == "red"]
    if not red:
        return None
    return "main's own check failed on " + "; ".join(
        f"{f.landed.commit[:10]} (PR {f.landed.pr}, run {f.run}{', ' + f.note if f.note else ''})" for f in red)


def pending(states: Iterable[Followed], now: datetime) -> list[tuple[Followed, timedelta]]:
    return [(f, now - f.landed.at) for f in states if f.state == "pending"]


# ---------------------------------------------------------------------------------------------------------------
# Reading GitHub and the clone.

# A read of GitHub that fails is tried again: three times in all, and for about five minutes while GitHub itself says that
# it is down (22 December: an outage of a minute stopped the queue).
OUTAGE: Final = re.compile(r"No server is currently available|HTTP 5\d\d|timeout|connection reset|unexpected EOF", re.I)
PAUSES: Final = (5, 10, 20, 40, 60, 60, 60, 60)


def read_again(attempt: int, error: str) -> float | None:
    """The seconds to wait before trying a failed read again; None to give up. `attempt`: 0 for the first."""
    return PAUSES[attempt] if attempt < (len(PAUSES) if OUTAGE.search(error) else 2) else None


@dataclass(frozen=True)
class Paused:
    """How often reads of GitHub had to be tried again, and for how long, since this process began."""
    times: int = 0
    seconds: float = 0.0

    def since(self, before: Paused) -> Paused:
        return Paused(self.times - before.times, self.seconds - before.seconds)


PAUSED: list[Paused] = [Paused()]     # the newest is the last: every reader pauses through `pause`


def paused() -> Paused:
    return PAUSED[-1]


def pause(seconds: float) -> None:
    PAUSED[:] = [Paused(paused().times + 1, paused().seconds + seconds)]
    time.sleep(seconds)


def gh_json(path: str) -> Any:
    attempt = 0
    while True:
        out = subprocess.run(["gh", "api", path], capture_output=True, text=True, check=False)
        if out.returncode == 0:
            return json.loads(out.stdout)
        wait = read_again(attempt, out.stderr)
        if wait is None:
            raise RuntimeError(f"gh api {path}: {out.stderr.strip()}")
        pause(wait)
        attempt += 1


def git(*args: str) -> str:
    out = subprocess.run(["git", *args], capture_output=True, text=True, check=False)
    if out.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:3])}: {out.stderr.strip()}")
    return out.stdout


def ts(s: str) -> datetime:
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


def attempt_of(j: Mapping[str, Any]) -> Attempt:
    done = j["status"] == "completed"
    return Attempt(int(j["id"]), int(j["run_attempt"]), j["head_sha"], ts(j["run_started_at"]), j["conclusion"] if done else None)


def attempts_of(repo: str, j: Mapping[str, Any]) -> list[Attempt]:
    """A run as the list shows it, which is its last attempt; the earlier ones too, unless that one succeeded."""
    last = attempt_of(j)
    if last.conclusion == "success" or last.number == 1:
        return [last]
    return [attempt_of(gh_json(f"repos/{repo}/actions/runs/{last.run}/attempts/{n}")) for n in range(1, last.number)] + [last]


PR_NUMBER: Final = re.compile(r"^Merge pull request #(\d+) |\(#(\d+)\)$")


def pr_of(subject: str) -> int | None:
    m = PR_NUMBER.search(subject)
    return None if m is None else int(m.group(1) or m.group(2))


TRAILER: Final = "Batch-of"
MEMBER: Final = re.compile(r"\b(\d+)@([0-9a-f]{40})\b")


def members_of(commit: str, message: str) -> tuple[int, ...]:
    """The changes that a batch's landing names in its message, each with its reviewed head. A name is only a claim: one counts
    if a merge of exactly that head, under that number, came to `main` with this commit."""
    line = next((l for l in message.splitlines() if l.startswith(f"{TRAILER}: ")), None)
    if line is None:
        return ()
    came: set[tuple[int, str]] = set()
    for l in git("log", "--merges", "--format=%P%x09%s", f"{commit}^1..{commit}").splitlines():
        parents, subject = l.split("\t", 1)
        if (n := pr_of(subject)) is not None:
            came.add((n, parents.split()[1]))
    return tuple(int(n) for n, head in MEMBER.findall(line) if (int(n), head) in came)


def history_of(tip: str, start: str) -> list[Landed]:
    """The first-parent commits from `start` to `tip`, both included, oldest first."""
    out: list[Landed] = []
    text = git("log", "--first-parent", "-m", "--reverse", "--no-renames", "--name-only", f"--format=%x01%H%x09%cI%x09%(trailers:key={TRAILER},separator=%x20)%x09%s",
               f"{start}^1..{tip}")
    for entry in text.split("\x01")[1:]:
        top, *rest = entry.splitlines()
        sha, at, trailer, subject = top.split("\t", 3)
        paths = [p for p in rest if p]
        out.append(Landed(sha, ts(at), pr_of(subject), change_routes.needs_integration(paths), members_of(sha, trailer)))
    if not out or out[0].commit != start:
        raise RuntimeError(f"{start[:10]} is not in the first-parent history of {tip[:10]}")
    return out


def resolutions_at(rev: str) -> list[Resolution]:
    names = git("ls-tree", "--name-only", rev, f"{RESOLUTIONS}/").splitlines()
    return [parse_resolution(Path(n).name, git("show", f"{rev}:{n}")) for n in names if n.endswith(".txt")]


@dataclass
class Watch:
    """The state of `main`'s landings, read again at each `look`: every run since `start`, since any may have been run
    again; the earlier attempts only of a run that changed."""
    repo: str
    start: str = START
    runs: dict[int, list[Attempt]] = field(default_factory=dict)
    history: list[Landed] = field(default_factory=list)

    def read_runs(self) -> None:
        since = self.history[0].at.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        page = 1
        while True:
            got = gh_json(f"repos/{self.repo}/actions/workflows/{WORKFLOW}/runs?branch=main&event=push&created=%3E%3D{since}"
                          f"&per_page=100&page={page}")["workflow_runs"]
            for j in got:
                known = self.runs.get(int(j["id"]), [])
                if not known or known[-1] != attempt_of(j):
                    self.runs[int(j["id"])] = attempts_of(self.repo, j)
            if len(got) < 100:
                return
            page += 1

    def look(self, landing: int | None = None) -> list[Followed]:
        """L1 to L4. `landing`: the pull request about to land, whose own resolutions count."""
        mine = f"refs/cleap/pull/{landing}"
        git("fetch", "-q", "origin", "+refs/heads/main:refs/remotes/origin/main",
            *([f"+refs/pull/{landing}/head:{mine}"] if landing is not None else []))
        tip = git("rev-parse", "origin/main").strip()
        if not self.history or self.history[-1].commit != tip:
            self.history = history_of(tip, self.start)
        self.read_runs()
        recorded = resolutions_at("origin/main")
        offered = [r for r in resolutions_at(mine) if r not in recorded] if landing is not None else []
        return follow(self.history, [a for run in self.runs.values() for a in run], recorded, offered, landing)


def report(states: Sequence[Followed], now: datetime) -> str:
    lines = ["| landed | PR | commit | state | run | |", "|---|---|---|---|---|---|"]
    for f in states:
        lines.append(f"| {f.landed.at.astimezone(timezone.utc):%d %b %H:%M} | {f.landed.pr or '-'} | `{f.landed.commit[:10]}` | "
                     f"{f.state} | {f.run or '-'} | {f.note} |")
    last = settled_before(states)
    count = {s: sum(1 for f in states if f.state == s) for s in ("verified", "resolved", "pending", "red")}
    lines += ["", ", ".join(f"{n} {s}" for s, n in count.items()) + ".",
              "Everything is settled up to " + ("no commit of these" if last is None else f"`{last.commit[:10]}` (PR {last.pr})") + "."]
    lines += [f"Pending for {age.total_seconds() / 60:.0f} min{', OVERDUE' if age > OVERDUE else ''}: `{f.landed.commit[:10]}` "
              f"(PR {f.landed.pr})" for f, age in pending(states, now)]
    return "\n".join(lines)


# ---------------------------------------------------------------------------------------------------------------

def self_test() -> int:
    """T1, on recorded and simulated data."""
    def T(hm: str) -> datetime:
        return datetime(2026, 12, 22, int(hm[:2]), int(hm[3:5]), tzinfo=timezone.utc)

    # 312 and 313 as they landed, with their runs' ids; the conclusions vary below.
    old, new, fix = "0a36e4d2".ljust(40, "0"), "67e8952c".ljust(40, "0"), "f" * 40
    history = [Landed(old, T("11:09"), 312, True), Landed(new, T("11:52"), 313, True)]

    def run(i: int, commit: str, started: str, conclusion: str | None, number: int = 1) -> Attempt:
        return Attempt(i, number, commit, T(started), conclusion)

    def states(*attempts: Attempt, **more: Any) -> list[State]:
        return [f.state for f in follow(more.pop("history", history), attempts, more.pop("recorded", ()), **more)]
    red_old, green_new = run(1, old, "11:09", "failure"), run(2, new, "11:52", "success")
    # Older red and newer green, whichever finished first: the older one stays red (`backstop_red` read the newest alone).
    assert states(red_old, green_new) == states(green_new, red_old) == ["red", "verified"]
    assert states(run(1, old, "11:09", "success"), run(2, new, "11:52", "failure")) == ["verified", "red"]
    assert states(run(1, old, "11:09", None), green_new) == ["pending", "verified"]
    # A rerun: under way, cancelled, failed again, successful.
    for conclusion, want in ((None, "red"), ("cancelled", "red"), ("failure", "red"), ("success", "verified")):
        assert states(red_old, run(1, old, "12:30", conclusion, 2), green_new) == [want, "verified"], conclusion
    assert states(run(1, old, "11:09", "success"), run(1, old, "12:30", "failure", 2), green_new)[0] == "red"
    assert states(run(1, old, "11:09", "cancelled"), green_new)[0] == "pending", "a cancelled run verifies nothing"
    assert states(green_new) == ["pending", "verified"], "a landing without a run"
    # Resolutions.
    good = Resolution(old, "a test pinned a refusal that PR 313 removes", 318)
    later = [*history, Landed(fix, T("13:00"), 318, True)]
    green_fix = run(3, fix, "13:00", "success")
    assert states(red_old, green_new, green_fix, history=later, recorded=[good]) == ["resolved", "verified", "verified"]
    assert states(red_old, green_new, recorded=[good])[0] == "red", "its repair hasn't landed"
    assert states(red_old, green_new, recorded=[replace(good, fixed_by=312)])[0] == "red", "it landed with the fault, not after"
    assert states(red_old, green_new, green_fix, history=later, recorded=[replace(good, commit=new)])[0] == "red"
    assert states(red_old, green_new, offered=[good], landing=318) == ["resolved", "verified"], "the repair may land"
    assert states(red_old, green_new, offered=[good], landing=319)[0] == "red", "another change's resolution"
    text = f"commit: {old}\ncause: {good.cause}\nfixed by: 318\n"
    assert parse_resolution(f"{old}.txt", text) == good
    for name, bad in ((f"{new}.txt", text), (f"{old}.txt", text.replace("cause: ", "")), (f"{old}.txt", text.replace("318", "it")),
                      (f"{old}.txt", text.replace(old, old[:10])), (f"{old}.txt", text + "more\n")):
        try:
            parse_resolution(name, bad)
        except ResolutionError:
            continue
        raise AssertionError(f"accepted {name}: {bad!r}")
    # A rerun of an old landing, on the list's second page, is seen at the next look.
    calls: list[str] = []
    listed = [{"id": i, "run_attempt": 1, "head_sha": old if i == 0 else new, "run_started_at": "2026-12-22T11:09:00Z",
               "status": "completed", "conclusion": "success"} for i in range(100, -1, -1)]

    def github(path: str) -> Any:
        calls.append(path)
        page = re.search(r"&page=(\d+)$", path)
        if page is None:
            return {**listed[-1], "run_attempt": 1, "conclusion": "success"}
        return {"workflow_runs": listed[(int(page.group(1)) - 1) * 100:int(page.group(1)) * 100]}
    real = globals()["gh_json"]
    globals()["gh_json"] = github
    try:
        w = Watch("o/r", history=list(history))
        w.read_runs()
        listed[-1].update(run_attempt=2, conclusion="failure", run_started_at="2026-12-22T12:30:00Z")
        w.read_runs()
    finally:
        globals()["gh_json"] = real
    assert states(*(a for r in w.runs.values() for a in r)) == ["red", "verified"] and len(calls) == 5, calls
    down = "gh: No server is currently available to service your request. Sorry about that."
    assert [read_again(k, down) for k in (0, 7, 8)] == [5, 60, None] and [read_again(k, "gh: Not Found (HTTP 404)") for k in (1, 2)] == [10, None]
    # Documentation: listed only when red. What stops the queue, what is settled, what is late.
    docs = [replace(history[0], code=False), history[1]]
    assert states(green_new, history=docs) == ["verified"] and states(red_old, green_new, history=docs) == ["red", "verified"]
    seen = follow(history, [red_old, green_new], ())
    assert "0a36e4d200 (PR 312, run 1)" in str(red_text(seen)) and settled_before(seen) is None
    seen = follow(history, [run(1, old, "11:09", "success")], ())
    assert red_text(seen) is None and settled_before(seen) == history[0]
    late = report(seen, T("13:00"))
    assert "Pending for 68 min, OVERDUE: `67e8952c00` (PR 313)" in late and "OVERDUE" not in report(seen, T("12:00")), late
    assert pr_of("Merge pull request #313 from a/b") == 313 and pr_of("Review (#316)") == 316 and pr_of("Fix #3 now") is None
    # The resolutions of this tree can be read.
    here = Path(__file__).resolve().parent.parent / RESOLUTIONS
    files = sorted(here.glob("*.txt")) if here.is_dir() else []
    for f in files:
        parse_resolution(f.name, f.read_text(encoding="utf-8"))
    print(f"main_checks: self-test passed (both orders, reruns, cancelled runs, resolutions; {len(files)} recorded)")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--since", default=START)
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    try:
        states = Watch(args.repo, git("rev-parse", f"{args.since}^{{commit}}").strip()).look()
    except (RuntimeError, KeyError, ResolutionError) as e:
        print(f"main_checks: {e}", file=sys.stderr)
        return 2
    print(report(states, datetime.now(timezone.utc)))
    return 1 if red_text(states) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
