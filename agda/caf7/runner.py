#!/usr/bin/env python3
"""Checks the sources of the Agda study, several at the same time (step CAF7; doc/reports/REPORT-CAF7.md). An experiment: the
check of the study, agda/scripts/check.sh, doesn't use it.

    runner.py STUDY OUT [--workers N] [--record FILE]

STUDY is a directory with src/ and cleap-agda.agda-lib, and `agda` must be the pinned one, on the PATH. If every source is
accepted, OUT/_build holds their interfaces, as after check.sh's own loop. OUT must not exist.

One run of Agda checks one source, after all that it imports. Each worker has a tree of its own, with a copy of the sources.
Before a run the worker gets the interfaces of what the source imports, from the store of what this run of the runner has
accepted. After it, Agda must say that it checked this source and no other. So nothing rests on the reading of the imports
here: with one import overlooked, Agda would check that module again and say so. An interface from elsewhere shows up in the
same way, or because Agda doesn't check the source at all. If sources seem to import each other, Agda decides about each.

The verdict doesn't depend on the order in which the workers finish. A source that fails stops only the sources that import
it. All others are still checked, and the report is in the order of the names.

Exit codes: 0 every source is accepted. 1 a source isn't. 2 no verdict: a worker was killed, or a run isn't what it should be.
"""
from __future__ import annotations

import argparse
import heapq
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from collections.abc import Callable, Iterable, Mapping, Sequence
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass, field, replace
from pathlib import Path
from queue import SimpleQueue
from typing import Final, Literal

Module = str
SOURCE: Final = re.compile(r"\.agda$|\.lagda$|\.lagda\.[^/]*$")
IMPORT: Final = re.compile(r"^\s*(?:open\s+)?import\s+(\S+)", re.M)
# What matters for finding the comments. In Agda `--` begins one only at the start of a word, and `{- -}` can be nested.
LEXEME: Final = re.compile(r'''(?P<text>"(?:\\.|[^"\\\n])*"|'\\?"')|(?P<line>(?<![^\s(){};.@"])--[^\n]*)|(?P<open>\{-)|(?P<close>-\})''')
BRACKET: Final = re.compile(r"\{-|-\}")
CHECKING: Final = re.compile(r"^ *Checking (\S+) \(", re.M)
LIBRARY: Final = "cleap-agda.agda-lib"


class NoVerdict(Exception):
    pass


@dataclass(frozen=True)
class Source:
    module: Module
    path: str                       # below the study, as check.sh names it
    text: str
    needs: frozenset[Module]        # what it imports of the study's sources


def without_comments(text: str) -> str:
    kept, at = [], 0
    while found := LEXEME.search(text, at):
        kept.append(text[at:found.end() if found["text"] else found.start()])
        at, depth = found.end(), 1 if found["open"] else 0
        while depth:                # in a block comment nothing else counts
            bracket = BRACKET.search(text, at)
            if not bracket:
                return "".join(kept)
            at, depth = bracket.end(), depth + (1 if bracket.group() == "{-" else -1)
    return "".join(kept) + text[at:]


def read_sources(study: Path) -> dict[Module, Source]:
    files = sorted((p for p in (study / "src").rglob("*") if p.is_file() and SOURCE.search(p.name)), key=lambda p: str(p).encode())
    if not files:
        raise NoVerdict("no Agda file under src")
    named = {SOURCE.sub("", str(p.relative_to(study / "src"))).replace("/", "."): p for p in files}
    if len(named) != len(files):
        raise NoVerdict("two sources have one module name")
    sources = {}
    for m, p in named.items():
        text = p.read_text(encoding="utf-8")
        sources[m] = Source(m, str(p.relative_to(study)), text, frozenset(IMPORT.findall(without_comments(text))) & named.keys())
    return sources


def closure(sources: Mapping[Module, Source], start: Iterable[Module]) -> frozenset[Module]:
    seen: set[Module] = set()
    waiting = list(start)
    while waiting:
        m = waiting.pop()
        if m not in seen:
            seen.add(m)
            waiting += sources[m].needs
    return frozenset(seen)


def users_of(sources: Mapping[Module, Source]) -> dict[Module, list[Module]]:
    users: dict[Module, list[Module]] = {m: [] for m in sources}
    for s in sources.values():
        for i in s.needs:
            users[i].append(s.module)
    return users


def urgency(sources: Mapping[Module, Source]) -> dict[Module, int]:
    """The bytes of the longest chain of sources that begins with this one and leads to its users. No times are recorded
    anywhere. A module in a cycle has the urgency 0, and is never ready."""
    users, value = users_of(sources), {m: 0 for m in sources}
    left = {m: len(u) for m, u in users.items()}
    ready = [m for m, n in left.items() if not n]
    while ready:
        m = ready.pop()
        value[m] = len(sources[m].text) + max((value[u] for u in users[m]), default=0)
        for i in sources[m].needs:
            left[i] -= 1
            if not left[i]:
                ready.append(i)
    return value


@dataclass(frozen=True)
class Ran:
    """One run of Agda, as the operating system and Agda's own output tell it."""
    module: Module
    code: int                       # negative: killed by that signal
    out: str
    begin: float
    end: float
    cpu: float
    peak_kb: int

    @property
    def checked(self) -> tuple[Module, ...]:
        return tuple(CHECKING.findall(self.out))


def agda(tree: Path, s: Source, home: Path, started: float) -> Ran:
    env = {k: v for k, v in os.environ.items() if k not in ("AGDA_DIR", "AGDA_EXEC_OPTIONS")} | {"HOME": str(home)}
    begin = time.monotonic() - started
    p = subprocess.Popen(["agda", s.path], cwd=tree, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert p.stdout is not None
    out = p.stdout.read().decode("utf-8", "replace")
    _, status, usage = os.wait4(p.pid, 0)
    p.stdout.close()
    p.returncode = os.waitstatus_to_exitcode(status)
    return Ran(s.module, p.returncode, out, begin, time.monotonic() - started, usage.ru_utime + usage.ru_stime, usage.ru_maxrss)


def interface_of(tree: Path, s: Source) -> Path:
    """Where Agda puts it: _build/<version>/agda/src/..."""
    found = list((tree / "_build").glob("*/agda/" + SOURCE.sub("", s.path) + ".agdai"))
    if len(found) != 1:
        raise NoVerdict(f"{len(found)} interfaces of {s.path} where one was expected")
    return found[0]


@dataclass(frozen=True)
class Accepted:
    ran: Ran


@dataclass(frozen=True)
class Refused:
    why: str                        # the words of check.sh
    ran: Ran
    stands: bool = False            # Agda accepts it, and only our rule for the first line doesn't: its users are still checked


@dataclass(frozen=True)
class Unknown:
    why: str
    ran: Ran | None


@dataclass(frozen=True)
class Blocked:
    by: tuple[Module, ...]          # the sources at fault, sorted


Outcome = Accepted | Refused | Unknown | Blocked


def stands(o: Outcome) -> bool:
    """Whether Agda accepts it, so that the store has its interface."""
    return isinstance(o, Accepted) or isinstance(o, Refused) and o.stands


def first_line(s: Source) -> str:
    """check.sh's words if the source breaks its rule for the first line, and otherwise nothing."""
    return "" if "--safe" in (s.text.splitlines() or [""])[0] else f"{s.path} doesn't ask for --safe on its first line"


@dataclass(frozen=True)
class Hooks:
    """Where the tests put faults. The runner itself never sets these."""
    before: Callable[[Source, Path], None] = lambda s, tree: None
    after: Callable[[Source, Path], None] = lambda s, tree: None
    sources: Callable[[dict[Module, Source]], dict[Module, Source]] = lambda all_: all_


@dataclass(frozen=True)
class Result:
    sources: Mapping[Module, Source]
    outcomes: Mapping[Module, Outcome]
    wall: float
    peak_kb: int                    # of all runs of Agda together, sampled

    @property
    def code(self) -> Literal[0, 1, 2]:
        kinds = {type(o) for o in self.outcomes.values()}
        return 2 if Unknown in kinds or self.outcomes.keys() != self.sources.keys() else 1 if kinds != {Accepted} else 0

    def report(self) -> str:
        """The same text for the same sources and the same faults, whatever the schedule was."""
        lines, said = [], ""
        names = sorted(self.outcomes, key=lambda m: self.sources[m].path.encode())
        for m in names:
            match self.outcomes[m]:
                case Refused(why, ran, stands):
                    lines.append(f"REFUSED     {why}" + ("" if stands else ":\n" + indent(message(ran.out))))
                case Unknown(why, _):
                    lines.append(f"NO VERDICT  {why}")
                case Blocked(by):
                    lines.append(f"not checked {self.sources[m].path}, because of {', '.join(by)}")
                case Accepted(_):
                    pass
            if not said and self.code == 1 and not isinstance(self.outcomes[m], Accepted):
                said = f"agda check: {self.first_words(m)}"
        accepted = sum(isinstance(o, Accepted) for o in self.outcomes.values())
        return "\n".join(lines + [f"{accepted} of {len(self.sources)} sources accepted"] + ([said] if said else [])) + "\n"

    def first_words(self, m: Module) -> str:
        """What check.sh, which takes the sources in the order of their names and stops, would say about this one."""
        o = self.outcomes[m]
        return o.why if isinstance(o, Refused) else f"{self.sources[m].path} is not accepted"


def message(out: str) -> str:
    """Agda's message without its account of the work, and without the names of temporary directories."""
    kept = [l for l in out.splitlines() if not CHECKING.match(l)]
    return re.sub(r"/\S*/worker-\d+/", "", "\n".join(kept))


def indent(text: str) -> str:
    return "\n".join("    " + l for l in text.splitlines())


@dataclass
class Memory:
    """The resident memory of the running Agdas together, read ten times a second."""
    peak_kb: int = 0
    done: threading.Event = field(default_factory=threading.Event)

    def watch(self) -> None:
        me = os.getpid()
        while not self.done.wait(0.1):
            total = 0
            for d in Path("/proc").iterdir():
                if d.name.isdigit():
                    try:
                        # The fields after the name, which is in brackets: state, parent, ...; the resident pages are the 24th of all.
                        fields = (d / "stat").read_text().rsplit(")", 1)[1].split()
                        if int(fields[1]) == me:
                            total += int(fields[21]) * (os.sysconf("SC_PAGE_SIZE") // 1024)
                    except (OSError, IndexError, ValueError):
                        continue        # it has ended meanwhile
            self.peak_kb = max(self.peak_kb, total)


def check(study: Path, out: Path, workers: int, hooks: Hooks = Hooks()) -> Result:
    if workers < 1:
        raise NoVerdict("no worker")
    out.mkdir()                     # it must be new: nothing of an earlier run is there
    started = time.monotonic()
    everything = read_sources(study)
    chosen = hooks.sources(dict(everything))
    sources = {m: replace(s, needs=s.needs & chosen.keys()) for m, s in chosen.items()}
    store, home = out / "store", out / "home"
    home.mkdir()
    store.mkdir()
    free: SimpleQueue[Path] = SimpleQueue()
    for n in range(workers):
        tree = out / f"worker-{n}"
        for s in everything.values():        # the sources alone: an interface that lies in the study isn't taken
            (tree / s.path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(study / s.path, tree / s.path)
        shutil.copyfile(study / LIBRARY, tree / LIBRARY)
        free.put(tree)

    def refused(s: Source, ran: Ran) -> Refused:
        return Refused(first_line(s) or f"{s.path} is not accepted", ran)

    def one(s: Source, imports: frozenset[Module], cycle: Sequence[Module] = ()) -> Outcome:
        """In a worker's thread. The store has the interfaces of all the imports, since the source is only ready then. For a
        source on a cycle, they are those that there are, and Agda looks at the rest itself."""
        tree = free.get()
        try:
            below = {tree / i.relative_to(store): i for i in (interface_of(store, sources[m]) for m in imports)}
            for lying in tree.rglob("*.agdai"):         # of an earlier source, which this one doesn't import
                if lying not in below:
                    lying.unlink()
            for here, there in below.items():
                if not here.exists():
                    here.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(there, here)
            hooks.before(s, tree)
            ran = agda(tree, s, home, started)
            hooks.after(s, tree)
            if ran.code < 0 or ran.code >= 128:
                return Unknown(f"{s.path}: Agda was killed (exit {ran.code})", ran)
            if cycle:
                return refused(s, ran) if ran.code else Unknown(f"{s.path} seemed to import itself, by way of {', '.join(cycle)}, and Agda accepts it", ran)
            if ran.code:
                extra = [m for m in ran.checked if m != s.module]
                if extra:
                    return Unknown(f"{s.path}: Agda checked {' '.join(extra)} again, which this run had accepted", ran)
                return refused(s, ran)
            if ran.checked != (s.module,):
                return Unknown(f"{s.path}: Agda should have checked {s.module} alone, and checked {' '.join(ran.checked) or 'nothing'}", ran)
            made = interface_of(tree, s)
            kept = store / made.relative_to(tree)
            if kept.exists():
                return Unknown(f"{s.path}: the store has its interface already", ran)
            kept.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(made, kept)
            rule = first_line(s)
            return Refused(rule, ran, stands=True) if rule else Accepted(ran)
        except NoVerdict as e:
            return Unknown(f"{s.path}: {e}", None)
        except OSError as e:
            return Unknown(f"{s.path}: {type(e).__name__}: {e.strerror}", None)
        finally:
            free.put(tree)

    memory = Memory()
    watcher = threading.Thread(target=memory.watch, daemon=True)
    watcher.start()
    outcomes: dict[Module, Outcome] = {}
    order, users = urgency(sources), users_of(sources)
    left = {m: len(s.needs) for m, s in sources.items()}
    ready = [(-order[m], m) for m, n in left.items() if not n]
    heapq.heapify(ready)
    running: dict[Future[Outcome], Module] = {}
    with ThreadPoolExecutor(workers) as pool:
        while ready or running:
            while ready and len(running) < workers:
                _, m = heapq.heappop(ready)
                running[pool.submit(one, sources[m], closure(sources, sources[m].needs))] = m
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                m = running.pop(f)
                outcomes[m] = f.result()
                if stands(outcomes[m]):
                    for u in users[m]:
                        left[u] -= 1
                        if not left[u]:
                            heapq.heappush(ready, (-order[u], u))
    # What is left imports a source that wasn't accepted, or lies on a cycle or above one.
    standing = frozenset(m for m, o in outcomes.items() if stands(o))
    faults = outcomes.keys() - standing
    for m in sorted(sources.keys() - outcomes.keys()):
        below = closure(sources, sources[m].needs)
        cycle = sorted(x for x in below | {m} if x in closure(sources, sources[x].needs))
        if m in cycle:
            outcomes[m] = one(sources[m], below & standing, cycle)
        else:
            outcomes[m] = Blocked(tuple(sorted(faults & below) or cycle))
    memory.done.set()
    watcher.join()
    for m in everything.keys() - outcomes.keys():
        outcomes[m] = Unknown(f"{everything[m].path} was never checked", None)
    result = Result(everything, outcomes, time.monotonic() - started, memory.peak_kb)
    if result.code == 0:
        kept_now = {str(p.relative_to(store)) for p in store.rglob("*.agdai")}
        wanted = {str(interface_of(store, s).relative_to(store)) for s in everything.values()}
        if kept_now != wanted:
            raise NoVerdict(f"the store holds other interfaces than those of the sources: {sorted(kept_now ^ wanted)}")
        (store / "_build").rename(out / "_build")
    return result


def record(result: Result) -> str:
    lines = ["module\tbegin\tend\tprocessor\tpeak kB\tchecked"]
    runs = [o.ran for o in result.outcomes.values() if not isinstance(o, Blocked) and o.ran is not None]
    lines += [f"{r.module}\t{r.begin:.2f}\t{r.end:.2f}\t{r.cpu:.2f}\t{r.peak_kb}\t{' '.join(r.checked)}" for r in sorted(runs, key=lambda r: r.begin)]
    return "\n".join(lines) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    p.add_argument("study", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--record", type=Path)
    a = p.parse_args(argv)
    try:
        result = check(a.study, a.out, a.workers)
    except (NoVerdict, FileExistsError) as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2
    if a.record:
        a.record.write_text(record(result), encoding="utf-8")
    print(result.report(), end="", file=sys.stdout if result.code == 0 else sys.stderr)
    return result.code


if __name__ == "__main__":
    sys.exit(main())
