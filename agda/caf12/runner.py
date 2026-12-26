#!/usr/bin/env python3
"""Checks each module of an Agda study by itself, several at the same time, within a limit of memory (step CAF12;
doc/reports/REPORT-CAF12.md). An experiment, after the runner of step CAF7. No check of the study uses it.

    runner.py AGDA STUDY LIST WORK [--workers N] [--budget MB] [--record FILE]

STUDY is a directory with the sources and an interface of every module, LIST a file with the modules' names. STUDY isn't
changed. WORK is a directory that the runner makes.

What is trusted, and what isn't. Agda and its own library are. The interfaces in STUDY aren't: each module is checked with
the ready interfaces of what it imports, and must give its own ready interface again, byte for byte. Imports have no cycles.
So if all modules pass, then by induction along the imports each ready interface is one that Agda makes from the sources
alone, and it doesn't matter in which order they were checked.

Memory. Each run of Agda gets a limit for its heap, which GHC's runtime enforces, and the limits of all that run together,
with OVERHEAD for each, never exceed the budget. A module first gets an equal share. If that was too little, or the system
killed the run, it is checked once more, with the whole budget and so alone.

What may be repeated. Only a run that ended for want of memory and said nothing else. A refusal is final. So is everything
that shouldn't happen: a result that is lost or comes twice, an interface that Agda finds out of date, an unknown exit code.

Exit codes: 0 every module is accepted. 1 a module is refused, whatever else happened. 2 no verdict.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from collections import Counter
from collections.abc import Callable, Iterable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from queue import SimpleQueue
from typing import Final, Literal, assert_never

type Module = str

TOP: Final = "CLeaPAuditedRoots"        # imports the one module of a run, as in steps CAF3 and CAF10
PRAGMA: Final = "{-# OPTIONS --safe --cubical-compatible #-}\n"
ATTEMPTS: Final = 2
OVERHEAD: Final = 150                   # MB of a run beside its heap: the program itself, and what the runtime keeps
CHECKING: Final = re.compile(r"^ *Checking (\S+) \(.*\)\.\n?", re.M)
ERROR: Final = re.compile(r"^(.+?):\d\S*: error: \[\w+", re.M)
HEAP: Final = re.compile(r"^agda: (?:Heap exhausted;|Current maximum heap size is .*|Use `\+RTS -M<size>' to increase it\.)\n?", re.M)


class NoVerdict(Exception):
    pass


# What one run of Agda shows. Everything down to `code_of` is a function of its arguments alone.

@dataclass(frozen=True)
class Raw:
    """One run of Agda, as the system and Agda's own output tell it."""
    code: int                           # negative: killed by that signal
    out: str
    made: Literal["none", "same", "other"]      # its interface, against the ready one


@dataclass(frozen=True)
class Accept:
    pass


@dataclass(frozen=True)
class Refuse:
    message: str


@dataclass(frozen=True)
class Short:
    """It ended for want of memory, and said nothing about the module."""
    why: str


@dataclass(frozen=True)
class Broken:
    """It shows nothing about the module, and would be no better a second time."""
    why: str


type Finding = Accept | Refuse | Short | Broken


def classify(m: Module, source: str, r: Raw) -> Finding:
    checked = tuple(CHECKING.findall(r.out))
    rest = CHECKING.sub("", r.out).strip()
    if again := [x for x in checked if x not in (TOP, m)]:
        return Broken(f"Agda checked {' '.join(sorted(set(again)))} too, so a ready interface is out of date")
    match r.code:
        case 0:
            if checked != (TOP, m):
                return Broken(f"Agda checked {' '.join(checked) or 'nothing'}")
            if rest:
                return Broken(f"Agda accepts it, and says: {rest}")
            return Accept() if r.made == "same" else Broken("Agda left no interface" if r.made == "none" else "Agda makes another interface than the ready one")
        case 42:                        # Agda's code for an error in a source
            found = ERROR.search(rest)
            if found and (found[1] == source or found[1].endswith("/" + source)):
                return Refuse(rest[found.start():])
            return Broken(f"Agda's error isn't in this source: {rest}")
        case 251 if rest and not HEAP.sub("", rest + "\n").strip():
            return Short("its heap reached the limit")
        case code if code == -signal.SIGKILL and not rest:
            return Short("it was killed")
        case code:
            return Broken(f"Agda ended with {code}" + (f", and had said: {rest}" if rest else ""))


# What all runs together show.

@dataclass(frozen=True)
class Issued:
    module: Module
    attempt: int


@dataclass(frozen=True)
class Returned:
    module: Module
    attempt: int
    finding: Finding


type Event = Issued | Returned


@dataclass(frozen=True)
class Accepted:
    pass


@dataclass(frozen=True)
class Refused:
    message: str


@dataclass(frozen=True)
class Unknown:
    why: str


type Verdict = Accepted | Refused | Unknown


def words(f: Finding) -> str:
    match f:
        case Accept(): return "accepted"
        case Refuse(message): return f"refused: {message}"
        case Short(why) | Broken(why): return why
        case _: assert_never(f)


def may_repeat(attempt: int, f: Finding) -> bool:
    return isinstance(f, Short) and attempt < ATTEMPTS


def verdict(events: Iterable[Event]) -> Verdict:
    """Of one module. The order of the events doesn't matter."""
    issued: Counter[int] = Counter()
    returned: dict[int, list[Finding]] = {}
    for e in events:
        if isinstance(e, Issued):
            issued[e.attempt] += 1
        else:
            returned.setdefault(e.attempt, []).append(e.finding)
    if not issued and not returned:
        return Unknown("it was never checked")
    for n, fs in sorted(returned.items()):
        if len(fs) > 1:
            return Unknown(f"the result of run {n} came {len(fs)} times: " + "; ".join(sorted(map(words, fs))))
        if not issued[n]:
            return Unknown(f"a result came for run {n}, which was never started: {words(fs[0])}")
    if sorted(issued.elements()) != list(range(1, len(issued) + 1)):
        return Unknown(f"it was started as run {', '.join(map(str, sorted(issued.elements())))}")
    if lost := sorted(issued.keys() - returned.keys()):
        return Unknown(f"no result came from run {lost[0]}")
    findings = [returned[n][0] for n in sorted(returned)]
    if not all(may_repeat(n, f) for n, f in enumerate(findings[:-1], 1)):
        return Unknown("it was checked again after " + "; ".join(map(words, findings)))
    match findings[-1]:
        case Accept(): return Accepted()
        case Refuse(message): return Refused(message)
        case Short(_) | Broken(_): return Unknown("; ".join(map(words, findings)))


def judge(modules: Iterable[Module], ledger: Iterable[Event]) -> dict[Module, Verdict]:
    of: dict[Module, list[Event]] = {m: [] for m in modules}
    strange: dict[Module, Verdict] = {}
    for e in ledger:
        if e.module in of:
            of[e.module].append(e)
        else:
            strange[e.module] = Unknown("it isn't in the list")
    return {m: verdict(es) for m, es in of.items()} | strange


def code_of(verdicts: Mapping[Module, Verdict]) -> Literal[0, 1, 2]:
    kinds = {type(v) for v in verdicts.values()}
    return 1 if Refused in kinds else 0 if kinds == {Accepted} else 2


# The study, and one run in it.

def module_of(path: str) -> Module:
    """The module of a source or of an interface, from its path below the study."""
    return re.sub(r"^(clients/)?(_build/[^/]+/agda/)?(src/|clients/)?|\.agdai?$", "", path).replace("/", ".")


@dataclass(frozen=True)
class Study:
    root: Path
    sources: Mapping[Module, str]       # paths below the root
    ready: Mapping[Module, str]


def read_study(root: Path, modules: Sequence[Module]) -> Study:
    """Every listed module must have one source and one ready interface, and every interface must be of a listed module.
    Otherwise the induction has a gap: Agda could load an interface that nobody checks."""
    twice = [m for m, n in Counter(modules).items() if n > 1]
    found: dict[str, dict[Module, list[str]]] = {".agda": {}, ".agdai": {}}
    for p in sorted(root.rglob("*")):
        if p.suffix in found and p.stem != TOP and p.is_file():
            path = p.relative_to(root).as_posix()
            found[p.suffix].setdefault(module_of(path), []).append(path)
    sources, ready = found[".agda"], found[".agdai"]
    bad = sorted({f"{m} is listed twice" for m in twice} | {f"{m} has {len(sources.get(m, []))} sources" for m in modules if len(sources.get(m, [])) != 1}
                 | {f"{m} has {len(ready.get(m, []))} ready interfaces" for m in modules if len(ready.get(m, [])) != 1}
                 | {f"there is an interface of {m}, which isn't listed" for m in ready.keys() - set(modules)})
    if bad or not modules:
        raise NoVerdict("; ".join(bad) or "no module")
    return Study(root, {m: sources[m][0] for m in modules}, {m: ready[m][0] for m in modules})


@dataclass(frozen=True)
class Hooks:
    """Where the trials put faults. The runner itself never sets these."""
    before: Callable[[Module, int, Path], None] = lambda m, n, tree: None       # Agda is about to start in this tree
    after: Callable[[Module, int, Path], None] = lambda m, n, tree: None        # it has ended
    raw: Callable[[Module, int, Raw], Raw] = lambda m, n, r: r
    deliver: Callable[[Returned], Sequence[Returned]] = lambda r: (r,)
    forgets: Callable[[Module], bool] = lambda m: False                         # never starts it


@dataclass(frozen=True)
class Cost:
    module: Module
    attempt: int
    limit: int                          # MB of heap
    begin: float
    end: float
    cpu: float
    peak: int                           # MB, resident
    said: str


@dataclass(frozen=True)
class Result:
    verdicts: Mapping[Module, Verdict]
    costs: tuple[Cost, ...]
    seconds: float
    peak: int                           # MB, resident, of all runs together, sampled

    @property
    def code(self) -> Literal[0, 1, 2]:
        return code_of(self.verdicts)

    def report(self) -> str:
        """The same text for the same sources and the same faults, whatever the schedule was."""
        lines = []
        for m, v in sorted(self.verdicts.items()):
            match v:
                case Refused(message): lines.append(f"REFUSED     {m}\n" + "\n".join("    " + l for l in message.splitlines()))
                case Unknown(why): lines.append(f"NO VERDICT  {m}: {why}")
                case Accepted(): pass
        accepted = sum(isinstance(v, Accepted) for v in self.verdicts.values())
        return "\n".join([*lines, f"{accepted} of {len(self.verdicts)} modules accepted"]) + "\n"

    def repeated(self) -> str:
        """Each run that needed another one, with its reason. So a repeated check never passes unseen."""
        again = {c.module for c in self.costs if c.attempt > 1}
        return "".join(f"run {c.attempt} of {c.module}, {c.limit} MB: {c.said.splitlines()[0]}\n" for c in sorted(self.costs, key=lambda c: (c.module, c.attempt)) if c.module in again)


@dataclass
class Memory:
    """The resident memory of the running Agdas together, read ten times a second (from step CAF7)."""
    peak_kb: int = 0
    done: threading.Event = field(default_factory=threading.Event)

    def watch(self) -> None:
        me, page = os.getpid(), os.sysconf("SC_PAGE_SIZE") // 1024
        while not self.done.wait(0.1):
            total = 0
            for d in Path("/proc").iterdir():
                if d.name.isdigit():
                    try:
                        # The fields after the name, which is in brackets: state, parent, ...; the resident pages are the 24th of all.
                        fields = (d / "stat").read_text().rsplit(")", 1)[1].split()
                        if int(fields[1]) == me:
                            total += int(fields[21]) * page
                    except (OSError, IndexError, ValueError):
                        continue        # it has ended meanwhile
            self.peak_kb = max(self.peak_kb, total)


def check(agda: str, root: Path, modules: Sequence[Module], work: Path, workers: int, budget: int, hooks: Hooks = Hooks()) -> Result:
    """`work` is a directory of the runner's own, which must be empty."""
    share, whole = budget // workers - OVERHEAD, budget - OVERHEAD
    if workers < 1 or share < 1:
        raise NoVerdict("no worker, or no memory for its heap")
    if work.resolve().is_relative_to(root.resolve()):
        raise NoVerdict(f"{work} is inside the study, so its copies would hold themselves")
    if any(work.iterdir()):
        raise NoVerdict(f"{work} isn't empty")
    study = read_study(root, modules)
    started = time.monotonic()
    trees: SimpleQueue[Path] = SimpleQueue()
    for n in range(workers):
        # Copies, not links: Agda writes into the file that is there.
        shutil.copytree(root, work / f"tree{n}")
        (work / f"home{n}").mkdir()
        trees.put(work / f"tree{n}")
    costs: list[Cost] = []
    came: SimpleQueue[Returned | int] = SimpleQueue()       # a number: a run has ended and gives back so much memory

    def one(m: Module, attempt: int, limit: int, tree: Path) -> Finding:
        mine = tree / study.ready[m]
        mine.unlink()
        (tree / f"src/{TOP}.agda").write_text(f"{PRAGMA}module {TOP} where\nimport {m}\n", encoding="utf-8")
        for old in tree.rglob(f"{TOP}.agdai"):
            old.unlink()
        env = {"HOME": str(work / f"home{tree.name.removeprefix('tree')}"), "LANG": "C.UTF-8", "PATH": os.environ["PATH"]}
        hooks.before(m, attempt, tree)
        begin = time.monotonic() - started
        p = subprocess.Popen([agda, f"src/{TOP}.agda", "+RTS", f"-M{limit}m", "-RTS"], cwd=tree, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert p.stdout is not None
        out = p.stdout.read().decode("utf-8", "replace").replace(f"{tree}/", "")     # no report names a worker
        _, status, usage = os.wait4(p.pid, 0)
        p.stdout.close()
        p.returncode = os.waitstatus_to_exitcode(status)
        end = time.monotonic() - started
        hooks.after(m, attempt, tree)
        ready = (root / study.ready[m]).read_bytes()
        made: Literal["none", "same", "other"] = "none" if not mine.exists() else "same" if mine.read_bytes() == ready else "other"
        finding = classify(m, study.sources[m], hooks.raw(m, attempt, Raw(p.returncode, out, made)))
        costs.append(Cost(m, attempt, limit, begin, end, usage.ru_utime + usage.ru_stime, usage.ru_maxrss // 1024, words(finding)))
        return finding

    def restore(m: Module, finding: Finding, tree: Path) -> None:
        """The next run in this tree must find what the first one found. Only a run that didn't go as it should can have
        touched other interfaces than its own."""
        for x in [m] if isinstance(finding, Accept | Refuse) else study.ready:
            shutil.copyfile(root / study.ready[x], tree / study.ready[x])

    def work_on(m: Module, attempt: int, limit: int) -> None:
        tree = trees.get()
        try:
            try:
                finding = one(m, attempt, limit, tree)
            except OSError as e:
                finding = Broken(f"{type(e).__name__}: {e.strerror}")
            restore(m, finding, tree)
            for r in hooks.deliver(Returned(m, attempt, finding)):
                came.put(r)
        finally:
            trees.put(tree)
            came.put(limit + OVERHEAD)

    memory = Memory()
    watcher = threading.Thread(target=memory.watch, daemon=True)
    watcher.start()
    ledger: list[Event] = []
    # The largest sources first, so that no worker is left with a long one at the end. Repeated ones wait behind them.
    todo = [(m, 1, share) for m in sorted(study.sources, key=lambda m: (-(root / study.sources[m]).stat().st_size, m)) if not hooks.forgets(m)]
    running, used = 0, 0
    with ThreadPoolExecutor(workers) as pool:
        while todo or running:
            while todo and running < workers and used + todo[0][2] + OVERHEAD <= budget:
                m, attempt, limit = todo.pop(0)
                running, used = running + 1, used + limit + OVERHEAD
                ledger.append(Issued(m, attempt))
                pool.submit(work_on, m, attempt, limit)
            assert running and used <= budget, "a run needs more than the whole budget"
            match came.get():
                case int(freed):
                    running, used = running - 1, used - freed
                case Returned(m, attempt, finding) as r:
                    ledger.append(r)
                    if may_repeat(attempt, finding) and Issued(m, attempt + 1) not in ledger and (m, attempt + 1, whole) not in todo:
                        todo.append((m, attempt + 1, whole))
    memory.done.set()
    watcher.join()
    return Result(judge(modules, ledger), tuple(sorted(costs, key=lambda c: c.begin)), time.monotonic() - started, memory.peak_kb // 1024)


def record(result: Result) -> str:
    lines = ["module\trun\tlimit MB\tbegin\tend\tprocessor\tpeak MB\tresult"]
    lines += [f"{c.module}\t{c.attempt}\t{c.limit}\t{c.begin:.2f}\t{c.end:.2f}\t{c.cpu:.2f}\t{c.peak}\t{c.said.splitlines()[0]}" for c in result.costs]
    return "\n".join(lines) + "\n"


def main() -> int:
    p = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    p.add_argument("agda")
    p.add_argument("study", type=Path)
    p.add_argument("list", type=Path)
    p.add_argument("work", type=Path)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--budget", type=int, default=4000)
    p.add_argument("--record", type=Path)
    a = p.parse_args()
    try:
        a.work.mkdir(parents=True)
        result = check(a.agda, a.study.resolve(), a.list.read_text(encoding="utf-8").split(), a.work.resolve(), a.workers, a.budget)
    except (NoVerdict, OSError) as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2
    if a.record:
        a.record.write_text(record(result), encoding="utf-8")
    print(result.repeated() + result.report() + f"{result.seconds:.0f} s, at most {result.peak} MB", file=sys.stdout if result.code == 0 else sys.stderr)
    return result.code


if __name__ == "__main__":
    sys.exit(main())
