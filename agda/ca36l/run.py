#!/usr/bin/env python3
"""Step CA36L: CA34S's client with CA35K's queue on a ledger that has one entry for each solved triple. It is compared with CA35K's own ledger and
with one that keeps every triple under six orders. CA35K's account follows each turn from the rows of the blocks. What is stored, what is looked
up and the times are counted (doc/reports/REPORT-CA36L.md). Run by hand; the study's check covers agda/clients/CA36L and agda/test/refused/CA36L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36l/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36l/run.py record'         the same, but write agda/ca36l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36l/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Families, turns, the account and the reading of counts
and times are those of CA35K's run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36l" / "recorded.txt"

type Members = tuple[int, ...]


class Ledger(Enum):
    """How an answer for a triple is kept. The value is the program's number for it."""
    ONE = 0
    CA35K = 1
    SIX = 2


SAYS: Final = {Ledger.ONE: "one entry", Ledger.CA35K: "CA35K's: six for the queue's, one for the client's", Ledger.SIX: "six entries"}


# What this comparison uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Load(Protocol):
    @property
    def name(self) -> str: ...
    @property
    def family(self) -> Family: ...
    @property
    def union(self) -> int: ...


class Truth(Protocol):
    @property
    def family(self) -> Family: ...


class Turn(Protocol):
    def numbers(self) -> list[int]: ...


class Seen(Protocol):
    low: int
    high: int
    drawn: int
    wasted: int
    returned: int


class Answer(Protocol):
    looks: tuple[Seen, ...]
    paid: tuple[Members, ...]
    queued: int


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_queue, _client = loaded("ca35k"), loaded("ca33r")

small: Callable[[random.Random], Iterator[Family]] = _queue.small
graphs: Callable[[random.Random, int], Iterator[tuple[int, frozenset[tuple[int, int]]]]] = _queue.graphs
like: Callable[[int, frozenset[tuple[int, int]], int], Family] = _queue.like
truth: Callable[[Family], Truth] = _queue.truth
all_groups: Callable[[int, random.Random], tuple[Members, ...]] = _queue.all_groups
schedules: Callable[[Family, tuple[Members, ...], bool], dict[str, tuple[Turn, ...]]] = _queue.schedules
any_turns: Callable[[Family, tuple[Members, ...], random.Random], tuple[Turn, ...]] = _queue.any_turns
in_parts: Callable[[tuple[Turn, ...], random.Random], tuple[Turn, ...]] = _queue.in_parts
answer: Callable[[str, int], Answer] = _queue.answer
followed: Callable[[Truth, Sequence[Turn], Answer], None] = _queue.followed      # CA35K's account from the rows: it stops at the first difference
queue_loads: Callable[[], Iterator[tuple[Load, tuple[Turn, ...], str, bool]]] = _queue.loads
ending: Callable[[Load, tuple[Turn, ...], str], tuple[Seen, int]] = _queue.ending
MALFORMED: Final[tuple[str, ...]] = _queue.MALFORMED
WAYS: Final[tuple[str, ...]] = (_queue.ALONE, _queue.QUEUE, _queue.PAIRS, _queue.TURNS)
timed: Callable[..., Sample] = _client.timed
spread: Callable[[list[float]], str] = _client.spread
LIMIT: Final[float] = _client.LIMIT
HEAP: Final[str] = _client.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36l: {message}")


def request(engine: str, family: Family, period: int, turns: Sequence[Turn], ledger: Ledger) -> str:
    return " ".join([engine, *map(str, (period, ledger.value, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()), len(turns), *(n for t in turns for n in t.numbers())))])


def entries_of(paid: Sequence[Members], drawn: int, ledger: Ledger) -> int:
    """How many entries for triples there must be, from what was paid. Only the queue's questions are drawn, and they are all triples."""
    triples = sum(len(q) == 3 for q in paid)
    match ledger:
        case Ledger.ONE:
            return triples
        case Ledger.SIX:
            return 6 * triples
        case Ledger.CA35K:
            return triples + 5 * drawn


# ---------------------------------------------------------------------------------------------------------------------
# Compared

@dataclass(frozen=True)
class Ending:
    limits: tuple[int, int]
    paid: tuple[Members, ...]
    stored: int


def compared(program: Program) -> list[str]:
    rng = random.Random(360)
    truths = [truth(f) for f in small(random.Random(33))] + [truth(like(size, near, rng.randrange(3))) for size, near in graphs(random.Random(341), 1500)]

    def ask(requests: list[str]) -> list[str]:
        """Four processes side by side. Each writes its own counts, which nobody reads."""
        size = len(requests) // 4 + 1
        with ThreadPoolExecutor(4) as pool:
            return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]

    def endings(period: int, turns: Sequence[tuple[Turn, ...]], ledger: Ledger) -> tuple[list[str], list[Ending]]:
        lines = ask([request("p", t.family, period, w, ledger) for t, w in zip(truths, turns, strict=True)])
        stored = ask([request("s", t.family, period, w, ledger) for t, w in zip(truths, turns, strict=True)])
        found = list[Ending]()
        for t, w, line, many in zip(truths, turns, lines, stored, strict=True):
            got = answer(line, len(w))
            followed(t, w, got)
            end = got.looks[-1]
            if int(many) != entries_of(got.paid, end.drawn, ledger):
                fail(f"{t.family}, {w}, {ledger}: {many} entries, for {got.paid}")
            found.append(Ending((end.low, end.high), got.paid, int(many)))
        return lines, found

    out = [f"compared: {len(truths)} families of up to 7 blocks. All groups of four are offered, with their members in any order. Each question that is paid tells",
           "something, none is paid twice, the limits are always around the number, and the queue pays and drops what CA35K's account says. With one entry and with six entries",
           "each line is the same, for all turns. other limits, other payments: families in which CA35K's ledger ends with others than one entry",
           "looks | turns | paid | entries: one | CA35K's | six | other limits | other payments"]
    groups = [all_groups(len(t.family.blocks), rng) for t in truths]
    for period in (0, 1):
        plans = [schedules(t.family, g, False) for t, g in zip(truths, groups, strict=True)]
        for title in (*WAYS, "any turns"):
            turns = [any_turns(t.family, g, rng) for t, g in zip(truths, groups, strict=True)] if title == "any turns" else [p[title] for p in plans]
            of = {ledger: endings(period, turns, ledger) for ledger in Ledger}
            (one, ends), (six, _), (_, before) = of[Ledger.ONE], of[Ledger.SIX], of[Ledger.CA35K]
            for t, w, a, b in zip(truths, turns, one, six, strict=True):
                if a != b:
                    fail(f"{t.family}, {w}: one entry and six entries differ: {a}; {b}")
            out.append(" | ".join(["after each solve" if period else "between the rounds", title, str(sum(len(e.paid) for e in ends)), *(str(sum(e.stored for e in of[k][1])) for k in Ledger),
                                   *(str(sum(getattr(a, what) != getattr(b, what) for a, b in zip(ends, before, strict=True))) for what in ("limits", "paid"))]))
            if title == "any turns":       # The same credit in parts gives the same.
                parts = [in_parts(w, rng) for w in turns]
                if [(e.limits, e.paid) for e in endings(period, parts, Ledger.ONE)[1]] != [(e.limits, e.paid) for e in ends]:
                    fail("in parts something else is paid")
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*out, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# What one request does

def loads() -> Iterator[tuple[Load, tuple[Turn, ...], str]]:
    """CA35K's requests: up to 2,000 questions in the queue, with repetitions"""
    for item, turns, title, every in queue_loads():
        if title in WAYS and every and item.name != "40 blocks in a path":     # There no triple is ever paid.
            yield item, turns, title


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; the upper limit first, a look after as many solves as there are further blocks",
             "cells: looked up by the readers; passed: entries that are passed over to make a row, and then a cell",
             "request | the number | turns | ledger | limits | from the queue | entries | cells | passed for rows | passed for cells"]
    for item, turns, title in loads():
        for ledger in Ledger:
            period = len(item.family.blocks) - 1
            line, ticks = program.work(request("e", item.family, period, turns, ledger))
            end, _ = ending(item, turns, line)
            stored = program.work(request("s", item.family, period, turns, ledger))[0]
            passed = program.functions(ticks, "CA36L.Entries")
            lines.append(" | ".join(map(str, [item.name, item.union, title, SAYS[ledger].partition(":")[0], f"{end.low}-{end.high}", end.drawn, stored,
                                              program.functions(ticks, "CA30R.Ledger")["look"], passed["row'45'of"], passed["cell'45'of"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "- | -", [], [])]
    for item, turns, title in loads():
        for ledger in Ledger:
            asked = request("e", item.family, len(item.family.blocks) - 1, turns, ledger)
            line = subprocess.run([str(program)], input=asked, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            ending(item, turns, line)
            plan.append((item.name, f"{title} | {SAYS[ledger].partition(':')[0]}", [asked], [line]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "turns and ledger", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | turns | ledger | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        runs: Sequence[Sample] = taken[name, way]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca36l"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca36l", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = _client.Program(root / "out" / "Main", root / "ca36l" / ".hpc")
    return made


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
