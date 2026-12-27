#!/usr/bin/env python3
"""How much memory the study jobs of the Agda check need (step CAF13, doc/reports/REPORT-CAF13.md).

    trials.py rules                     the shim's two rules, against a table. A second
    trials.py cases                     the real script on a small study: a wrong file, kills, a cancelled job. A minute
    trials.py sources DIR               the sources that each job checks first, into DIR, which must not exist. Five minutes
    trials.py job DIR PART LOG          one job, with those sources ready: each call of Agda into LOG, a new file. 15 minutes
        --only A,B --serial             these groups alone; one group at a time
        --memory MB                     the kernel gives all runs together only so much, and kills
        --budget MB --needs LOG         calls wait until the memory that they needed in LOG fits into the budget
    trials.py dealt LOG...              each file under clients and test/refused is checked by exactly one job
    trials.py table LOG...              the largest calls, the peak, and the bound for each job

Everything works on copies of HEAD. The script is agda/scripts/check.sh as it is, but for the changes in EDITS. It needs Nix,
root and control groups of version 1. Exit codes: 0 as expected, 1 not. Run it from the root of the repository.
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
from collections import Counter
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))

import shim                             # noqa: E402

CORES: Final = 4                        # of GitHub's machine for a public repository, and of this one
STUDIES: Final = ("studies1", "studies2", "studies3")


@dataclass(frozen=True)
class Call:
    """One run of Agda, as the shim wrote it down."""
    place: str
    file: str
    attempt: int
    came: float
    begin: float
    end: float
    cpu: float
    code: int
    cause: str
    rss: int                            # MB, resident, the largest
    group: int                          # MB, all that the kernel charged to it, with files that it read
    live: int                           # MB of the heap that were in use at a collection
    heap: int                           # MB that GHC's runtime had taken from the system
    checked: int                        # modules
    said: str


@dataclass(frozen=True)
class Job:
    code: int
    seconds: float
    peak: int                           # MB: the kernel's count of memory that is no file's, of all runs together, 20 times a second
    resident: int                       # MB: the sum of the runs' resident memory, which counts shared pages each time
    said: str
    calls: tuple[Call, ...]


def replace_once(text: str, old: str, new: str) -> str:
    assert text.count(old) == 1, f"found {text.count(old)} times: {old!r}"
    return text.replace(old, new)


# The changes to the script. `ready` brings the interfaces of the sources, which the script checks all the same.
READY: Final = ('cp -r "$here/src" "$here/clients" "$here/test" "$here/cleap-agda.agda-lib" "$tmp/"\ncd "$tmp"\n', 'cp -r "$CAF13_READY" "$tmp/_build"\n')
ONLY: Final = "agda_files clients | grep -v '^clients/main/'; agda_files test/refused; } }\n"
SERIAL: Final = ('xargs -P "$(nproc)"', "xargs -P 1")


def edited(script: str, ready: bool, only: Sequence[str], serial: bool) -> str:
    if ready:
        script = replace_once(script, READY[0], READY[0] + READY[1])
    if only:                            # the files of the other groups aren't seen; their modules are there to be imported
        script = replace_once(script, ONLY, ONLY.removesuffix(" }\n") + f" | grep -E '/({'|'.join(only)})/'; }}\n")
        script = replace_once(script, "part_of[$g]=${STUDIES[i % ${#STUDIES[@]}]}", "part_of[$g]=studies1")
    return replace_once(script, *SERIAL) if serial else script


def the_agda() -> str:
    return subprocess.run(["nix-shell", "--pure", str(HERE.parent / "toolchain.nix"), "--run", "type -p agda"], capture_output=True, text=True, check=True).stdout.strip()


def checkout(to: Path) -> None:
    packed = subprocess.run(["git", "archive", "HEAD", "agda"], cwd=HERE.parent.parent, capture_output=True, check=True).stdout
    to.mkdir(parents=True, exist_ok=True)
    subprocess.run(["tar", "x", "-C", str(to)], input=packed, check=True)


def run(agda: str, tree: Path, part: str, memory: int = 0, budget: int = 0, needs: Mapping[str, int] = {}, kill: str = "", ready: Path | None = None,
        cancel: Callable[[Path], bool] = lambda out: False) -> Job:
    """The script on one part, in a control group of its own. `cancel` is asked again and again whether to stop the job."""
    group = Path(f"/sys/fs/cgroup/memory/caf13-{os.getpid()}-{threading.get_ident()}")
    group.mkdir()
    try:
        if memory:
            (group / "memory.limit_in_bytes").write_text(f"{memory}M")
        with tempfile.TemporaryDirectory(prefix="caf13-") as d:
            out, bin_ = Path(d) / "out", Path(d) / "bin"
            out.mkdir()
            bin_.mkdir()
            (bin_ / "agda").write_text(f'#!/bin/sh\nexec {sys.executable} -I -S {HERE / "shim.py"} "$@"\n')
            (bin_ / "agda").chmod(0o755)
            (Path(d) / "needs").write_text(json.dumps(dict(needs)))
            env = {k: v for k, v in os.environ.items() if not k.startswith("CLEAP_")} | {
                "PATH": f"{bin_}:{os.environ['PATH']}", "LANG": "C.UTF-8", "CLEAP_AGDA_TOOLCHAIN": "1", "CAF13_AGDA": agda, "CAF13_GROUP": str(group), "CAF13_OUT": str(out),
                "CAF13_BUDGET": str(budget or ""), "CAF13_NEEDS": str(Path(d) / "needs"), "CAF13_KILL": kill, "CAF13_READY": str(ready or "")}
            start = time.time()
            with open(Path(d) / "said", "wb") as said:
                p = subprocess.Popen(["bash", str(tree / "agda/scripts/check.sh"), part], env=env, stdin=subprocess.DEVNULL, stdout=said, stderr=subprocess.STDOUT, start_new_session=True)
                peak = resident = 0
                stopped = False
                while p.poll() is None:
                    peak = max(peak, int(re.findall(r"^total_rss (\d+)", (group / "memory.stat").read_text(), re.M)[0]))
                    resident = max(resident, sum(resident_of(pid) for pid in pids(group)))
                    if not stopped and cancel(out):
                        os.killpg(p.pid, signal.SIGTERM)
                        stopped = True
                    time.sleep(0.05)
            seconds = time.time() - start
            while stopped and alive(p.pid):     # after a cancelled job the shims may still be writing
                time.sleep(0.05)
            calls = tuple(sorted((Call(**json.loads(f.read_text())) for f in out.glob("*.json")), key=lambda c: c.begin))
            return Job(p.returncode, seconds, peak >> 20, resident >> 20, (Path(d) / "said").read_text(encoding="utf-8", errors="replace"), calls)
    finally:
        group.rmdir()


def alive(session: int) -> bool:
    """Whether a process of this session still runs; one that has ended and waits for its parent doesn't."""
    for d in Path("/proc").iterdir():
        try:
            state, _, _, its = (d / "stat").read_text().rsplit(")", 1)[1].split()[:4] if d.name.isdigit() else ("Z", "", "", "0")
        except OSError:
            continue
        if state != "Z" and int(its) == session:
            return True
    return False


def pids(group: Path) -> list[str]:
    found: list[str] = []
    for f in group.glob("*/cgroup.procs"):
        try:
            found += f.read_text().split()
        except OSError:
            continue                    # the run has ended meanwhile
    return found


def resident_of(pid: str) -> int:
    try:
        return int(Path("/proc", pid, "statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    except (OSError, IndexError):
        return 0


# Logs.

def write(log: Path, name: str, job: Job) -> None:
    head = {"job": name, "code": job.code, "seconds": round(job.seconds, 1), "peak": job.peak, "resident": job.resident, "last": job.said.strip().splitlines()[-1][:3000]}
    start = min(c.begin for c in job.calls)
    lines = [json.dumps(head)] + [json.dumps({**asdict(c), "came": round(c.came - start, 2), "begin": round(c.begin - start, 2), "end": round(c.end - start, 2), "cpu": round(c.cpu, 2),
                                              "said": c.said if c.cause or not c.file.startswith("test/refused/") and c.code else ""}) for c in job.calls]
    log.write_text("\n".join(lines) + "\n", encoding="utf-8")


@dataclass(frozen=True)
class Log:
    name: str
    code: int
    seconds: float
    peak: int
    resident: int
    calls: tuple[Call, ...]


def read(log: Path) -> Log:
    head, *calls = map(json.loads, log.read_text(encoding="utf-8").splitlines())
    return Log(head["job"], head["code"], head["seconds"], head["peak"], head["resident"], tuple(Call(**c) for c in calls))


def grouped(calls: Sequence[Call]) -> list[Call]:
    return [c for c in calls if c.place.startswith("group-")]


# The commands.

@dataclass
class Tally:
    good: int = 0
    all: int = 0

    def add(self, name: str, ok: bool, detail: str = "") -> None:
        self.good, self.all = self.good + ok, self.all + 1
        print(f"{'ok      ' if ok else 'FAILED  '}{name}" + ("" if ok else f"\n{detail}"), flush=True)

    def end(self) -> int:
        print(f"{self.good} of {self.all} as expected")
        return 0 if self.all and self.good == self.all else 1


def rules() -> int:
    t = Tally()
    for signal_, kills, cancelled, want in ((0, 0, False, ""), (9, 1, False, "memory"), (9, 0, False, "unknown"), (15, 0, False, "unknown"), (11, 0, False, "unknown"), (11, 1, False, "unknown"),
                                            (15, 0, True, "cancelled"), (9, 1, True, "cancelled"), (0, 0, True, "cancelled")):
        got = shim.cause(signal_, kills, cancelled)
        t.add(f"signal {signal_}, {kills} kills by the kernel{', cancelled' if cancelled else ''}: {want or 'no cause'}", got == want, got)
    plain, wrong = "Checking M (/t/M.agda).\n", "Checking M (/t/M.agda).\n/t/M.agda:3.5-6: error: [UnequalTerms]\n"
    causes: tuple[shim.Cause, ...] = ("", "memory", "cancelled", "unknown")
    t.add("only a first run that the kernel killed, and that had said nothing, is repeated",
          [(c, n, o) for c in causes for n in (1, 2) for o in (plain, wrong) if shim.may_repeat(c, n, o)] == [("memory", 1, plain)])
    calls = [Call("group-G", f, n, 0, 0, 0, 0, 0, "", 0, 0, 0, 0, 0, "") for f, n in (("a", 1), ("a", 2), ("b", 1), ("b", 1))]
    t.add("a repeated run counts once, and a file that is checked twice counts twice", first_runs(calls) == {"a": 1, "b": 2}, str(first_runs(calls)))
    return t.end()


HEAD: Final = "{-# OPTIONS --safe --cubical-compatible #-}\n"
BIG: Final = """open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data N : Set where
  z : N
  s : N → N
add : N → N → N
add z m = m
add (s n) m = s (add n m)
pow : Nat → N
pow zero = s z
pow (suc n) = add (pow n) (pow n)
big : pow 16 ≡ add (pow 16) z
big = refl
"""


def module(name: str, says: str = "2 + 2 ≡ 4", more: str = "") -> str:
    return f"{HEAD}module {name} where\nopen import Basis\n{more}\nfour : {says}\nfour = refl\n"


def wrong(name: str, more: str = "") -> str:
    return module(name, "2 + 2 ≡ 5", more).replace(HEAD, HEAD + "-- expect: UnequalTerms\n")


BASIS: Final = f"{HEAD}module Basis where\nopen import Agda.Builtin.Nat public\nopen import Agda.Builtin.Equality public\n"
LARGE: Final = "\n" + BIG.replace("open import Agda.Builtin.Nat\nopen import Agda.Builtin.Equality\n", "")
# `studies1` gets the groups A1 and D1.
SMALL: Final[Mapping[str, str]] = {
    "src/Basis.agda": BASIS, **{f"clients/{g}/Good.agda": module(f"{g}.Good") for g in ("A1", "B1", "C1", "D1")}, **{f"test/refused/{g}/Bad.agda": wrong(f"{g}.Bad") for g in ("A1", "B1", "C1", "D1")}}


@dataclass(frozen=True)
class Case:
    name: str
    code: int
    says: str                           # in the script's words
    ends: Mapping[str, tuple[tuple[int, str], ...]]     # some files, with the exit code and the cause of each run
    changes: Mapping[str, str] = field(default_factory=dict)
    memory: int = 0
    budget: int = 0
    kill: str = ""
    cancel: Callable[[Path], bool] = lambda out: False


A, D, BAD = "clients/A1/Good.agda", "clients/D1/Good.agda", "test/refused/A1/Bad.agda"
SLOW: Final = module("A1.Good", more=LARGE)         # four seconds, and about a gigabyte
PLAIN_CASES: Final = (
    Case("the small study as it is", 0, "studies1: 1 sources; groups", {A: ((0, ""),), D: ((0, ""),), BAD: ((42, ""),)}),
    Case("a client is wrong", 1, "a client was not accepted", {A: ((42, ""),)}, {A: module("A1.Good", "2 + 2 ≡ 5")}),
    Case("a client is killed, nobody knows by whom", 1, "a client was not accepted", {A: ((137, "unknown"),)}, {A: SLOW}, kill=A),
    Case("a file that must be refused is killed", 1, "a client was not accepted", {BAD: ((137, "unknown"),)}, {BAD: wrong("A1.Bad", LARGE)}, kill=BAD),
    Case("the kernel kills a client for want of memory", 1, "a client was not accepted", {A: ((137, "memory"),)}, {A: SLOW}, memory=400),
    Case("a killed client isn't repeated if nobody knows why, although calls wait for memory", 1, "a client was not accepted", {A: ((137, "unknown"),)}, {A: SLOW}, kill=A, budget=2000),
    Case("two large clients at once: the kernel kills one", 1, "a client was not accepted", {}, {A: module("A1.Good", more=LARGE), D: module("D1.Good", more=LARGE)}, memory=1500),
    Case("the same, and the killed one is repeated alone", 0, "studies1: 1 sources; groups", {}, {A: module("A1.Good", more=LARGE), D: module("D1.Good", more=LARGE)}, memory=1500, budget=1500),
    Case("the same, and one of them is wrong", 1, "a client was not accepted", {}, {A: module("A1.Good", "2 + 2 ≡ 5", LARGE), D: module("D1.Good", more=LARGE)}, memory=1500, budget=1500),
    Case("the job is cancelled", -15, "", {A: ((143, "cancelled"),)}, {A: module("A1.Good", more=LARGE.replace("16", "20"))}, cancel=lambda out: len(list(out.glob("*.json"))) >= 4),
)


def soon_after(records: int, seconds: float) -> Callable[[Path], bool]:
    seen: list[float] = []

    def ask(out: Path) -> bool:
        if not seen and len(list(out.glob("*.json"))) >= records:
            seen.append(time.time())
        return bool(seen) and time.time() - seen[0] >= seconds
    return ask


CASES: Final = (*PLAIN_CASES,
    # The version and the source have run. One client runs, and the other waits for its memory.
    Case("the job is cancelled while a call waits for memory: it never starts", -15, "", {A: ((143, "cancelled"),), D: ((143, "cancelled"),)},
         {A: module("A1.Good", more=LARGE), D: module("D1.Good", more=LARGE)}, budget=1000, cancel=soon_after(2, 1.5)),
)


def cases(agda: str) -> int:
    t = Tally()
    for c in CASES:
        with tempfile.TemporaryDirectory(prefix="caf13-small-") as d:
            tree = Path(d)
            checkout(tree)
            for x in ("src", "clients", "test"):
                shutil.rmtree(tree / "agda" / x)
            for path, text in ({**SMALL, **c.changes}).items():
                (tree / "agda" / path).parent.mkdir(parents=True, exist_ok=True)
                (tree / "agda" / path).write_text(text, encoding="utf-8")
            job = run(agda, tree, "studies1", c.memory, c.budget, kill=c.kill, cancel=c.cancel)
        ends = {f: tuple((x.code, x.cause) for x in job.calls if x.file == f) for f in SMALL}
        ok = job.code == c.code and c.says in job.said and all(ends[f] == e for f, e in c.ends.items())
        causes = Counter(x.cause for x in job.calls if x.cause)
        if "at once" in c.name or "the same" in c.name:
            ok = ok and causes["memory"] >= 1 and set(causes) == {"memory"}
        if "waits for memory: it" in c.name:
            ok = ok and sorted(x.cpu > 0 for x in job.calls if x.cause) == [False, True]
        t.add(f"{c.name}: exit {c.code}; {', '.join(f'{n} by {w}' for w, n in causes.items()) or 'no kill'}; {sum(x.attempt > 1 for x in job.calls)} repeated", ok, f"exit {job.code}\n{ends}\n{job.said[-1500:]}")
    return t.end()


def sources(agda: str, d: Path) -> int:
    with tempfile.TemporaryDirectory(prefix="caf13-") as tmp:
        checkout(Path(tmp))
        shutil.copytree(Path(tmp) / "agda", d)
        shutil.rmtree(d / "caf13", ignore_errors=True)
        script = Path(tmp) / "agda/scripts/check.sh"
        # The script itself, but it hands over the interfaces instead of going on to the groups.
        script.write_text(replace_once(script.read_text(encoding="utf-8"), "studies1() {\n  check_sources\n", f"studies1() {{\n  check_sources\n  cp -r _build {d}/_build; echo ready; return\n"), encoding="utf-8")
        job = run(agda, Path(tmp), "studies1")
    write(d / "sources.jsonl", "sources", job)
    print(f"exit {job.code}, {job.seconds:.0f} s, peak {job.peak} MB")
    return 0 if job.code == 0 and "ready" in job.said.splitlines() else 1


def job(agda: str, d: Path, part: str, log: Path, only: Sequence[str], serial: bool, memory: int, budget: int, needs: Path | None) -> int:
    assert not log.exists(), f"{log} exists"
    expected: dict[str, int] = {}
    for c in read(needs).calls if needs else ():
        expected[c.file] = max(expected.get(c.file, 0), c.rss)
    with tempfile.TemporaryDirectory(prefix="caf13-") as tmp:
        checkout(Path(tmp))
        script = Path(tmp) / "agda/scripts/check.sh"
        script.write_text(edited(script.read_text(encoding="utf-8"), True, only, serial), encoding="utf-8")
        r = run(agda, Path(tmp), part, memory, budget, expected, ready=d / "_build")
    write(log, part, r)
    causes = Counter(c.cause for c in r.calls if c.cause)
    print(f"{part}: exit {r.code}, {r.seconds:.0f} s, {len(r.calls)} calls, peak {r.peak} MB, resident {r.resident} MB, killed {dict(causes)}, repeated {sum(c.attempt > 1 for c in r.calls)}\n{r.said.strip().splitlines()[-1][:300]}")
    return 0 if r.code == 0 else 1


def first_runs(calls: Sequence[Call]) -> Counter[str]:
    return Counter(c.file for c in calls if c.attempt == 1)


def dealt(logs: Sequence[Path]) -> int:
    """Against the files of the study, read here and not by the script."""
    names = subprocess.run(["git", "ls-files", "agda/clients", "agda/test/refused"], cwd=HERE.parent.parent, capture_output=True, text=True, check=True).stdout.split()
    files = {n.removeprefix("agda/") for n in names if re.search(r"\.(agda|lagda)$|\.lagda\.[^/]*$", n) and not n.startswith("agda/clients/main/")}
    beside = {f for f in files if re.fullmatch(r"clients/[^/]*|test/refused/[^/]*", f)}
    count: Counter[str] = Counter()
    for log in map(read, logs):
        mine = grouped(log.calls)
        count += first_runs(mine)
        print(f"{log.name}: exit {log.code}, {len({c.place for c in mine})} groups, {len(mine)} calls, each once: {len({(c.file, c.attempt) for c in mine}) == len(mine)}")
    missing, extra, twice = files - beside - count.keys(), count.keys() - (files - beside), {f for f, n in count.items() if n > 1}
    print(f"{len(files)} files: {len(beside)} beside the directories, which the job `modules` has; {len(files - beside)} in the three jobs; missing {sorted(missing)}, unknown {sorted(extra)}, twice {sorted(twice)}")
    return 1 if missing or extra or twice else 0


def bound(calls: Sequence[Call]) -> int:
    """No order of the groups can need more: at most CORES groups run at once, and each has one Agda at a time."""
    top: dict[str, int] = {}
    for c in grouped(calls):
        top[c.place] = max(top.get(c.place, 0), c.rss)
    return sum(sorted(top.values())[-CORES:])


def table(logs: Sequence[Path]) -> int:
    print("job\texit\tseconds\tcalls\tpeak, MB\tsum of resident, MB\tlargest call, MB\tbound, MB\tkilled for memory\trepeated\twaited, s\tlost to kills, s")
    for path in logs:
        log = read(path)
        g = log.calls
        lost = sum(c.end - c.begin for c in g if c.cause == "memory")
        print(f"{path.stem}\t{log.code}\t{log.seconds:.0f}\t{len(g)}\t{log.peak}\t{log.resident}\t{max(c.rss for c in g)}\t{bound(g)}\t{sum(c.cause == 'memory' for c in g)}\t{sum(c.attempt > 1 for c in g)}\t{sum(c.begin - c.came for c in g):.0f}\t{lost:.0f}")
    print("\nfile\tjob\tlive heap, MB\theap taken, MB\tresident, MB\tresident / live\tcpu, s")
    every = [(c, path.stem) for path in logs for c in read(path).calls]
    for c, name in sorted(every, key=lambda x: -x[0].rss)[:25]:
        print(f"{c.file}\t{name}\t{c.live}\t{c.heap}\t{c.rss}\t{c.rss / c.live if c.live else float("nan"):.2f}\t{c.cpu:.0f}")
    whole = [c for c, _ in every if c.heap]
    print(f"\n{len(whole)} calls with GHC's figures: resident less heap taken, from {min(c.rss - c.heap for c in whole)} to {max(c.rss - c.heap for c in whole)} MB")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(prog="trials.py")
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("rules")
    sub.add_parser("cases")
    sub.add_parser("sources").add_argument("directory", type=Path)
    j = sub.add_parser("job")
    j.add_argument("directory", type=Path)
    j.add_argument("part", choices=STUDIES)
    j.add_argument("log", type=Path)
    j.add_argument("--only", default="")
    j.add_argument("--serial", action="store_true")
    j.add_argument("--memory", type=int, default=0)
    j.add_argument("--budget", type=int, default=0)
    j.add_argument("--needs", type=Path)
    for name in ("dealt", "table"):
        sub.add_parser(name).add_argument("logs", type=Path, nargs="+")
    a = ap.parse_args()
    match a.command:
        case "rules": return rules()
        case "dealt": return dealt(a.logs)
        case "table": return table(a.logs)
        case "cases": return cases(the_agda())
        case "sources": return sources(the_agda(), a.directory.resolve())
        case _: return job(the_agda(), a.directory.resolve(), a.part, a.log, [g for g in a.only.split(",") if g], a.serial, a.memory, a.budget, a.needs)


if __name__ == "__main__":
    sys.exit(main())
