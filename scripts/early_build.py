#!/usr/bin/env python3
"""An early build raced against the ordinary one (step I12.2, doc/TASK-I12.md L5; doc/CHECKS.md CB3).

A pull request's build job starts `fetch` in the background and goes on as if there were no early build: it restores
its ordinary stores and starts its ordinary build, through `race`. Beside that, `fetch` looks for the early build of
the very tree under test, or of one that differs in documentation only (the rule is `early_refusal` in
scripts/store-artifact.py), waits for it if it is still going,
downloads its store and unpacks it into a directory of its own, which gets its final name only when it is complete.
  - If the ordinary build ends first, its result is the job's, and the fetch is stopped.
  - If the store is complete first, the ordinary build is stopped, everything it wrote (its store and its outputs) is
    deleted, the early store takes the store's place, and the build runs to its end on it, with the same arguments.
So a partly unpacked store is never read, the two stores are never merged, and no build waits for an early one. Whatever
goes wrong with the early build, the ordinary one goes on.

Usage:
    scripts/early_build.py fetch --repo OWNER/NAME --tree TREE --head SHA --pr N --dir DIR
    scripts/early_build.py race --early DIR --store DIR [--outputs DIR] -- COMMAND ...
    scripts/early_build.py --self-test

`race` runs COMMAND with LAKE_CACHE_DIR set to the store, exits with the status of the build that counts, and prints one
line `early-build: {...}` (`Told`), which scripts/merge-log.py reads. DIR need not exist: then it only runs COMMAND.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest.mock
import zipfile
from collections.abc import Callable
from dataclasses import asdict, dataclass, fields, replace
from pathlib import Path
from typing import Any, Final, Literal

Outcome = Literal["used", "none", "late", "broken"]

LINE: Final = "early-build: "
BUILT: Final = re.compile(rb"^\S+ \[\d+/\d+\] Built ")
ZSTD: Final = b"\x28\xb5\x2f\xfd"


@dataclass(frozen=True)
class Fetch:
    """How far the fetch has come; times in seconds, None for a phase that hasn't ended (or never began)."""
    run: int | None = None          # the early build that may be used
    lookup_s: float | None = None
    wait_s: float | None = None     # for a build that was still going
    fetch_s: float | None = None
    unpack_s: float | None = None
    mb: int | None = None
    failed: bool = False            # a store was found but not fetched whole
    why: str = ""                   # why there is none, what failed, or how its tree differs from the one under test


@dataclass(frozen=True)
class Told:
    """The job's line in its log."""
    outcome: Outcome                # used; none (no early build may be used); late (the ordinary one ended first); broken
    fetch: Fetch
    first_s: float                  # the ordinary build, to its end or until it was stopped
    second_s: float                 # the build on the early store
    built_first: int                # modules compiled by each
    built_second: int
    status: int
    whole_s: float | None = None    # one clock from the start of the race to the verdict, changing the store included (I13 Q8);
                                    # None: a log from before step I13


def render(t: Told) -> str:
    return LINE + json.dumps(asdict(t))


def parse_line(line: str) -> Told | None:
    """The line of `render`, wherever a log's time stamp ends; None for any other. An altered one is an error."""
    m = re.fullmatch(r"(?:\S+Z )?" + re.escape(LINE) + r"(\{.*\})\s*", line)
    if m is None:
        return None
    d: dict[str, Any] = json.loads(m.group(1))
    if set(d) | {"whole_s"} != {f.name for f in fields(Told)} or set(d["fetch"]) != {f.name for f in fields(Fetch)}:
        raise ValueError(f"not an early build's line: {line[:200]}")
    return Told(**{**d, "fetch": Fetch(**d["fetch"])})


def write_whole(path: Path, text: str) -> None:
    """So that a reader sees the old text or the new one."""
    part = path.with_suffix(".part")
    part.write_text(text, encoding="utf-8")
    os.replace(part, path)


# ---------------------------------------------------------------------------------------------------------------
# The fetch, beside the build.

STATUS: Final = "fetch.json"
PID: Final = "pid"
STORE: Final = "store"              # there when, and only when, the store is complete


def unpack(archive: Path, name: str, into: Path) -> None:
    """GitHub serves an artifact uploaded without an archive as it is, and any other in a zip."""
    with archive.open("rb") as f:
        zipped = f.read(4) != ZSTD
    if zipped:
        with zipfile.ZipFile(archive) as z:
            z.extract(name, archive.parent)
        archive = archive.parent / name
    into.mkdir()
    subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(into)], check=True, capture_output=True)
    if not any(into.iterdir()):
        raise ValueError("an empty store")


def answered(f: Fetch) -> bool:
    """A finished look-up says what it found: a run, or why there is none. `race` may read a note at any moment, and it takes
    a look-up without a run for "none"."""
    return f.lookup_s is None or f.run is not None or f.failed or bool(f.why)


def fetch(find: list[str], download: Callable[[str, Path], None], d: Path) -> Fetch:
    """`find`: the command that prints what scripts/store-artifact.py find-early does, line by line."""
    d.mkdir(parents=True)
    write_whole(d / PID, str(os.getpid()))
    seen = Fetch()

    def note(new: Fetch) -> Fetch:
        assert answered(new), new
        write_whole(d / STATUS, json.dumps(asdict(new)))
        return new
    note(seen)
    began = time.monotonic()

    def since() -> float:
        nonlocal began
        was, began = began, time.monotonic()
        return round(began - was, 1)
    try:
        said: dict[str, str] = {}
        with subprocess.Popen(find, stdout=subprocess.PIPE, text=True) as p:
            assert p.stdout is not None
            for line in p.stdout:
                key, _, value = line.rstrip("\n").partition("=")
                said[key] = value
                if key == "waiting":
                    seen = note(replace(seen, run=int(value), lookup_s=since()))
        took = since()
        seen = replace(seen, lookup_s=took) if seen.lookup_s is None else replace(seen, wait_s=took)
        if said.get("found") != "true":
            return note(replace(seen, run=None, why=said.get("reason") or "the search failed"))
        seen = note(replace(seen, run=int(said["run"]), why=said["reason"]))     # in one note with the time: see `answered`
        archive = d / "archive"
        download(said["artifact"], archive)
        seen = note(replace(seen, fetch_s=since(), mb=archive.stat().st_size >> 20))
        unpack(archive, said["name"], d / "unpacking")
        seen = note(replace(seen, unpack_s=since()))
        os.rename(d / "unpacking", d / STORE)
        return seen
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as e:
        return note(replace(seen, failed=True, why=" ".join(str(e).split())[:300]))


def from_github(repo: str) -> Callable[[str, Path], None]:
    def download(artifact: str, to: Path) -> None:
        with to.open("wb") as f:
            subprocess.run(["gh", "api", f"repos/{repo}/actions/artifacts/{int(artifact)}/zip"], stdout=f, check=True)
    return download


# ---------------------------------------------------------------------------------------------------------------
# The race.

@dataclass
class Build:
    """A build in a process group of its own, its output passed on and its compiled modules counted."""
    command: list[str]
    store: Path
    built: int = 0

    def __post_init__(self) -> None:
        self.began = time.monotonic()
        self.process = subprocess.Popen(self.command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True,
                                        env={**os.environ, "LAKE_CACHE_DIR": str(self.store)})
        self.reader = threading.Thread(target=self.pass_on, daemon=True)
        self.reader.start()

    def pass_on(self) -> None:
        assert self.process.stdout is not None
        for line in self.process.stdout:
            self.built += BUILT.match(line) is not None
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()

    def seconds(self) -> float:
        return round(time.monotonic() - self.began, 1)

    def end(self) -> int:
        """Waits for the end; the status."""
        status = self.process.wait()
        self.reader.join()
        return status

    def stop(self) -> int | None:
        """Kills the whole group and waits until nothing of it is left. The status, if the build had ended by itself."""
        stop_group(self.process.pid)
        status = self.end()
        for _ in range(300):
            try:
                os.killpg(self.process.pid, 0)
            except ProcessLookupError:
                return None if status == -signal.SIGKILL else status
            time.sleep(0.1)
        raise RuntimeError("the stopped build left a process behind")


def stop_group(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def stop_fetch(early: Path) -> Fetch:
    """Ends the fetch, if it is still going, and says how far it came."""
    try:
        pid = int((early / PID).read_text(encoding="utf-8"))
        proc = Path(f"/proc/{pid}/cmdline")
        if proc.exists() and Path(__file__).name.encode() in proc.read_bytes():   # not another process with its number
            stop_group(pid)
        return Fetch(**json.loads((early / STATUS).read_text(encoding="utf-8")))
    except (OSError, ValueError, TypeError) as e:
        return Fetch(why=f"no fetch ran ({type(e).__name__})")


def race(command: list[str], early: Path, store: Path, outputs: Path, poll: float = 0.5) -> Told:
    began = time.monotonic()

    def whole() -> float:
        return round(time.monotonic() - began, 1)
    arrived = early / STORE
    first_s, built_first = 0.0, 0
    if not arrived.is_dir():
        first = Build(command, store)
        status: int | None = None
        while status is None and not arrived.is_dir():
            try:
                status = first.process.wait(timeout=poll)
            except subprocess.TimeoutExpired:
                pass
        status = first.stop() if status is None else first.end()
        first_s, built_first = first.seconds(), first.built
        if status is not None:     # the ordinary build ended, green or red, before anything was changed
            verdict_s = whole()
            seen = stop_fetch(early)
            outcome: Outcome = "broken" if seen.failed else "none" if seen.run is None and seen.lookup_s is not None else "late"
            if not early.is_dir():
                outcome = "none"
            shutil.rmtree(early, ignore_errors=True)
            return Told(outcome, seen, first_s, 0.0, built_first, 0, status, verdict_s)
        print(f"The early build's store is complete: the ordinary build was stopped after {first_s:.0f} s", flush=True)
    seen = stop_fetch(early)
    for old in (store, outputs):
        if old.exists():
            shutil.rmtree(old)
    store.parent.mkdir(parents=True, exist_ok=True)
    os.rename(arrived, store)
    second = Build(command, store)
    status, second_s, verdict_s = second.end(), second.seconds(), whole()     # before the deletion, which takes its time
    shutil.rmtree(early, ignore_errors=True)
    return Told("used", seen, first_s, second_s, built_first, second.built, status, verdict_s)


def summary(t: Told) -> str:
    f = t.fetch
    times = ", ".join(f"{what} {s:.0f} s" for what, s in (("look-up", f.lookup_s), ("wait", f.wait_s), ("fetch", f.fetch_s),
                                                          ("unpacking", f.unpack_s)) if s is not None)
    if t.outcome == "used":
        return (f"CB3: built from the early build of run {f.run}, {f.why or 'of this very tree'} ({times}); the ordinary build was stopped "
                f"after {t.first_s:.0f} s; compiled on the early store: {t.built_second}")
    why = {"none": f.why, "late": "the ordinary build ended first", "broken": f"it could not be fetched: {f.why}"}
    return f"CB3: no early build used: {why[t.outcome]}" + (f" ({times})" if times else "")


# ---------------------------------------------------------------------------------------------------------------

# A build for the tests: it reads its "store", takes a while, writes there and to the outputs from a child process too,
# and is red when its source is.
FAKE_BUILD: Final = """
import os, pathlib, subprocess, sys, time
store, out, seconds = pathlib.Path(os.environ["LAKE_CACHE_DIR"]), pathlib.Path("out"), float(sys.argv[1])
store.mkdir(exist_ok=True); out.mkdir(exist_ok=True)
if (store / "whole").exists():
    print("fetched all"); sys.exit(int(pathlib.Path("red").exists()))
assert not (store / "part").exists(), "a partly unpacked store was read"
child = "import pathlib,time\\nfor i in range(10**6): pathlib.Path('out/child').write_text(str(i)); time.sleep(0.01)"
p = subprocess.Popen([sys.executable, "-c", child])
print("\\u2714 [1/2] Built A (1s)", flush=True); (store / "a").write_text("a"); (out / "a").write_text("a")
time.sleep(seconds); p.kill(); p.wait()
print("\\u2714 [2/2] Built B (1s)"); (store / "b").write_text("b")
sys.exit(int(pathlib.Path("red").exists()))
"""


def self_test() -> int:
    """T2: the early store wins, loses, arrives broken, arrives as the build ends, is there already, never comes."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "whole").write_text("")
        (root / "build.py").write_text(FAKE_BUILD)
        for name, args in (("good", ["whole"]), ("empty", ["-T", "/dev/null"])):
            subprocess.run(["tar", "--zstd", "-cf", str(root / name), "-C", tmp, *args], check=True)
        good = (root / "good").read_bytes()
        (root / "broken").write_bytes(good[:-5])
        with zipfile.ZipFile(root / "zipped", "w") as z:
            z.write(root / "good", "n")

        def finder(delay: float, going: bool, found: bool = True, why: str = "") -> list[str]:
            text = "print('waiting=7', flush=True); " if going else ""
            text += f"import time; time.sleep({delay}); " + ("print('found=true\\nrun=7\\nname=n\\nartifact=1\\nreason=" + why + "')" if found
                                                              else "print('found=false\\nreason=none for this tree')")
            return [sys.executable, "-c", text]

        def one(build_s: float, find: list[str] | None, archive: str = "good", slow: float = 0.0, red: bool = False,
                head_start: float = 0.0) -> Told:
            work = root / "work"
            shutil.rmtree(work, ignore_errors=True)
            work.mkdir()
            if red:
                (work / "red").write_text("")
            (work / "store").mkdir()
            (work / "store" / "ordinary").write_text("")
            pid = 0
            if find is not None:
                pid = os.fork()
                if pid == 0:        # the background step of ci.yml, in a session of its own
                    os.setsid()

                    def download(_: str, to: Path) -> None:
                        shutil.copy(root / archive, to)
                        time.sleep(slow)
                    fetch(find, download, work / "early")
                    os._exit(0)
                while not (work / "early" / STATUS).exists():
                    time.sleep(0.01)
                time.sleep(head_start)
            here = os.getcwd()
            os.chdir(work)
            try:
                told = race([sys.executable, str(root / "build.py"), str(build_s)], work / "early", work / "store", work / "out", 0.05)
            finally:
                os.chdir(here)
            if pid:
                os.waitpid(pid, 0)
            left = sorted(p.name for p in (work / "store").iterdir())
            # Never merged: the store is the early build's alone or the ordinary one alone, and so are the outputs.
            assert left == (["whole"] if told.outcome == "used" else ["a", "b", "ordinary"]), left
            assert not (work / "early").exists() and (told.outcome != "used" or not any((work / "out").iterdir()))
            # Q8: one clock around both builds and the change of store between them.
            assert told.whole_s is not None and told.whole_s >= round(told.first_s + told.second_s - 0.2, 1), told
            old = render(told).replace(f', "whole_s": {told.whole_s}', "")     # a log from before step I13
            assert old != render(told) and parse_line(old) == replace(told, whole_s=None)
            assert parse_line(render(told)) == told == parse_line("2026-12-22T11:00:00.1Z " + render(told))
            return told
        red_green = ((False, 0), (True, 1))
        for red, status in red_green:       # the verdict is the source's, whichever build gives it
            t = one(30, finder(0.3, True), red=red)
            assert (t.outcome, t.status, t.built_first, t.built_second) == ("used", status, 1, 0) and t.first_s < 20, t
            assert t.fetch.wait_s is not None and t.fetch.unpack_s is not None and t.fetch.run == 7
            t = one(0.3, finder(30, True), red=red)
            assert (t.outcome, t.status, t.built_first) == ("late", status, 2) and t.first_s < 20 and t.fetch.wait_s is None, t
            t = one(1.0, finder(0, False), "broken", red=red)
            assert (t.outcome, t.status, t.built_first) == ("broken", status, 2), t
        assert one(1.0, finder(0, False), "empty").outcome == "broken" and one(1.0, finder(0, False), "missing").outcome == "broken"
        assert one(30, finder(0, False), "zipped").outcome == "used"
        t = one(30, finder(0, False), head_start=1.0)
        assert (t.outcome, t.first_s, t.built_first) == ("used", 0.0, 0), "a store that is there first needs no ordinary build"
        delete = shutil.rmtree

        def slowly(path: Path, ignore_errors: bool = False) -> None:
            time.sleep(1.0 if path.name == "early" else 0.0)
            delete(path, ignore_errors=ignore_errors)
        with unittest.mock.patch.object(shutil, "rmtree", slowly):
            t = one(30, finder(0, False), head_start=1.0)
        assert t.outcome == "used" and t.second_s < 1.0, f"the deletion counted as building (PR 647's first run): {t}"
        assert one(0.3, finder(0, False), slow=30).outcome == "late"
        assert "of this very tree" in summary(t) and not t.fetch.why
        t = one(30, finder(0, False, why="its tree differs"))
        assert t.outcome == "used" and "its tree differs" in summary(t) and "very tree" not in summary(t), summary(t)
        t = one(0.5, finder(0, False, found=False))
        assert (t.outcome, t.fetch.why) == ("none", "none for this tree") and "none for this tree" in summary(t)
        assert one(0.1, None).outcome == "none", "main's run has no fetch"
        assert answered(Fetch()) and answered(Fetch(run=7, lookup_s=0.4)) and answered(Fetch(lookup_s=0.4, why="none for this tree"))
        assert not answered(Fetch(lookup_s=0.4)), "the note that a build ending just then took for none (PR 542's first run)"
        for k in range(6):                  # it arrives as the build ends: one of the two, whole
            t = one(0.3, finder(0.15 + 0.04 * k, False))
            assert t.outcome in ("used", "late") and t.status == 0, t
    assert parse_line("early-build: used run 5") is None and parse_line("x early-build: {}") is None
    print("early_build: self-test passed (wins, loses, broken, as the build ends, there before, never; green and red)")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fetch")
    for name in ("--repo", "--tree", "--head", "--pr", "--dir"):
        f.add_argument(name, required=True)
    r = sub.add_parser("race")
    r.add_argument("--early", required=True, type=Path)
    r.add_argument("--store", required=True, type=Path)
    r.add_argument("--outputs", default=Path(".lake/build"), type=Path)
    r.add_argument("command", nargs="+")
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    if args.cmd == "fetch":
        try:
            os.setsid()             # `race` ends the fetch by its process group
        except PermissionError:     # it leads one already
            pass
        find = [sys.executable, str(Path(__file__).resolve().parent / "store-artifact.py"), "find-early", "--repo", args.repo,
                "--tree", args.tree, "--head", args.head, "--pr", args.pr, "--wait", "3600"]
        print(fetch(find, from_github(args.repo), Path(args.dir)))
        return 0
    told = race(args.command, args.early, args.store, args.outputs)
    print(render(told), flush=True)
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a", encoding="utf-8") as out:
            out.write(summary(told) + "\n")
    return told.status if told.status >= 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
