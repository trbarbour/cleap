"""Stands in for `agda` in a disposable copy of the study, runs the real one, and writes down what each call needed (step
CAF13; doc/reports/REPORT-CAF13.md). trials.py starts it; no check of the study uses it. It needs root and control groups of
version 1. The settings come in the environment:

    CAF13_AGDA     the real Agda
    CAF13_GROUP    a control group for memory. Each run gets one of its own below it, so a kill for want of memory has a name
    CAF13_OUT      a directory; each run leaves one file of JSON there
    CAF13_BUDGET   MB for all runs together, if calls are to wait for memory; else empty. CAF13_NEEDS, a file of JSON, then
                   says what each file is expected to need
    CAF13_KILL     a file whose first run is killed soon after its start, by nobody in particular; else empty

If calls wait for memory, a run that the kernel killed for want of it is done once more, alone. Nothing else is repeated.
"""
from __future__ import annotations

import fcntl
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time
from collections.abc import Callable
from pathlib import Path
from types import FrameType
from typing import Final, Literal

type Cause = Literal["", "memory", "cancelled", "unknown"]

UNFORESEEN: Final = 600                 # MB for a file that CAF13_NEEDS doesn't name
CHECKING: Final = re.compile(r"^ *Checking \S+ \(.*\)\.\n?", re.M)


def cause(signal_: int, oom_kills: int, cancelled: bool) -> Cause:
    """Why a run ended by a signal. The kernel counts its own kills in the run's control group, and somebody who wants the
    whole job to stop tells the shim. If neither did, nobody knows, and that is said."""
    if cancelled:
        return "cancelled"
    if not signal_:
        return ""
    return "memory" if oom_kills and signal_ == signal.SIGKILL else "unknown"


def may_repeat(why: Cause, attempt: int, out: str) -> bool:
    return why == "memory" and attempt == 1 and not CHECKING.sub("", out).strip()


class Places:
    """The memory that the runs of all shims have reserved, in one file that they lock."""

    def __init__(self, file: Path, budget: int) -> None:
        self.file, self.budget = file, budget

    def change(self, need: int) -> bool:
        """Reserve so much, or give it back if it is 0. A run that needs more than the budget waits until it is alone."""
        with open(self.file, "a+", encoding="utf-8") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            f.seek(0)
            held: dict[str, int] = {p: n for p, n in json.loads(f.read() or "{}").items() if Path("/proc", p).exists() and p != str(os.getpid())}
            ok = not need or not held or sum(held.values()) + need <= self.budget
            if ok and need:
                held[str(os.getpid())] = need
            f.seek(0)
            f.truncate()
            f.write(json.dumps(held))
            return ok

    def wait(self, need: int, stopped: Callable[[], bool]) -> None:
        """Until the memory is reserved, or nobody wants it any more."""
        while not stopped() and not self.change(need):
            time.sleep(0.05)


def record(to: Path, facts: dict[str, object]) -> None:
    with open(f"{to}.json", "x", encoding="utf-8") as f:
        f.write(json.dumps(facts))


def main() -> int:
    env = os.environ
    out, parent, budget = Path(env["CAF13_OUT"]), Path(env["CAF13_GROUP"]), int(env["CAF13_BUDGET"] or 0)
    args = sys.argv[1:]
    file = next((a for a in args if a.endswith(".agda")), "")
    here = Path.cwd().name
    places = Places(out / "places", budget)
    expected: dict[str, int] = json.loads(Path(env["CAF13_NEEDS"]).read_text(encoding="utf-8")) if budget else {}
    need = expected.get(file, UNFORESEEN)
    child: subprocess.Popen[bytes] | None = None
    cancelled = False

    def stop(number: int, frame: FrameType | None) -> None:
        nonlocal cancelled
        cancelled = True
        if child is not None and child.returncode is None:
            child.send_signal(number)
    for s in (signal.SIGTERM, signal.SIGINT):
        signal.signal(s, stop)

    attempt = 1
    while True:
        came = time.time()
        if budget:
            places.wait(need, lambda: cancelled)
        name = f"{time.time_ns()}-{os.getpid()}-{attempt}"      # the time too: the system uses a process number again within a job
        if cancelled:                   # before there was anything to stop
            places.change(0)
            record(out / name, {"place": here, "file": file, "attempt": attempt, "came": came, "begin": time.time(), "end": time.time(), "cpu": 0.0, "code": 128 + signal.SIGTERM,
                                "cause": "cancelled", "rss": 0, "group": 0, "live": 0, "heap": 0, "checked": 0, "said": ""})
            return 128 + signal.SIGTERM
        group, stats = parent / name, out / f"{name}.rts"
        group.mkdir()

        def enter() -> None:
            (group / "cgroup.procs").write_text("0")
        begin = time.time()
        child = subprocess.Popen([env["CAF13_AGDA"], *args], env={k: v for k, v in env.items() if not k.startswith("CAF13_")} | {"GHCRTS": f"-t{stats} --machine-readable"},
                                 stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, preexec_fn=enter)
        if cancelled:                   # the signal came while Agda was being started
            child.terminate()
        if file and file == env["CAF13_KILL"] and attempt == 1:
            threading.Timer(0.3, child.kill).start()
        assert child.stdout is not None
        text = child.stdout.read()
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        end = time.time()
        kills = int(re.findall(r"^oom_kill (\d+)", (group / "memory.oom_control").read_text(), re.M)[0])
        high = int((group / "memory.max_usage_in_bytes").read_text())
        group.rmdir()
        if budget:
            places.change(0)
        said = text.decode("utf-8", "replace")
        why = cause(-min(child.returncode, 0), kills, cancelled)
        rts = dict(re.findall(r'\("(\w+)", "([^"]*)"\)', stats.read_text())) if stats.exists() else {}
        stats.unlink(missing_ok=True)
        code = child.returncode if child.returncode >= 0 else 128 - child.returncode
        record(out / name, {"place": here, "file": file, "attempt": attempt, "came": came, "begin": begin, "end": end, "cpu": usage.ru_utime + usage.ru_stime,
                  "code": code, "cause": why, "rss": usage.ru_maxrss // 1024, "group": high >> 20, "live": int(rts.get("max_live_bytes", 0)) >> 20,
                  "heap": int(rts.get("max_mem_in_use_bytes", 0)) >> 20, "checked": len(CHECKING.findall(said)), "said": CHECKING.sub("", said)[-600:]})
        if not (budget and may_repeat(why, attempt, said)):
            sys.stdout.write(said)
            return code
        attempt, need = 2, budget


if __name__ == "__main__":
    sys.exit(main())
