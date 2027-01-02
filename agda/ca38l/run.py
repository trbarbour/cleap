#!/usr/bin/env python3
"""Step CA38L: the test of the whole ledger, carried from look to look beside CA37S's queues. Each request is answered by five ways to read the limits at a look, over the same client and the same queues:
CA37S, which makes the test again each time; this step's, which carries it along, with two kinds of looks; and two that make no test at all and read the client's own limits and the queues. The first
three must give the same lines. The other two must do the same work, and what they read is compared. CA37D's account from the rows of the blocks judges whose turn it is, what was paid for whom, and
every number. What is published must be the cut of all readings until then (doc/reports/REPORT-CA38L.md). Run by hand; the study's check covers agda/clients/CA38L and agda/test/refused/CA38L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38l/run.py check'          answers, what the looks say, and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38l/run.py record'         the same, but write agda/ca38l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38l/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families, the account from rows and the tools are those of CA37D's run.py and of
the steps that it loads. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from dataclasses import dataclass
from functools import partial
from multiprocessing import get_context
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38l" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("f", "f 0", "f 0 0 1", "s 1 0 1 1 1 1 0 0", "a 1 0 1 1 1 1 0 0 1", "b 0 0 1 1 1 1 0 0 1 5 5", "x 1 0 1 1 1 1 0 0 1 5", "f 1 0 1 1 1 1 1 0 1 5")

type Row = tuple[int, ...]
type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Load(Protocol):
    @property
    def name(self) -> str: ...
    @property
    def family(self) -> Family: ...
    @property
    def union(self) -> int: ...


class Program(Protocol):
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


class Seen(Protocol):
    """A look: what it read (`own`), what is published, the probes, and what is left"""
    @property
    def own(self) -> tuple[int, int]: ...
    @property
    def low(self) -> int: ...
    @property
    def high(self) -> int: ...
    @property
    def width(self) -> int: ...
    @property
    def probes(self) -> int: ...
    @property
    def left(self) -> int: ...


class Answer(Protocol):
    @property
    def seen(self) -> tuple[Seen, ...]: ...
    @property
    def regions(self) -> tuple[object, ...]: ...
    @property
    def paid(self) -> tuple[Members, ...]: ...
    @property
    def end(self) -> Seen: ...


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_turns = loaded("ca37d")
_regions = sys.modules["ca36d_run"]

small: Final[Callable[[random.Random], Iterator[Family]]] = _regions.small
images: Final[Callable[[], dict[int, Block]]] = _regions.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _regions.families_of_five
two_sides: Final[Callable[[int, random.Random], Iterator[Family]]] = _regions.two_sides
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _regions.family_of
everything: Final[Callable[[Family], int]] = _regions.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _regions.side_by_side
earlier_loads: Final[Callable[[], Iterator[Load]]] = _regions.earlier_loads
request: Final[Callable[..., str]] = _regions.request
new_program: Final[Callable[[Path, Path], Program]] = _regions.new_program
timed: Final[Callable[..., Sample]] = _regions.timed
spread: Final[Callable[[list[float]], str]] = _regions.spread
# CA37D's printed lines are of the same form. Its own limits are what a look read, and those by region are what is published.
answer: Final[Callable[[str, int, bool], Answer]] = _turns.answer
looked_at: Final[Callable[[Family, Answer, str], tuple[bool, bool]]] = _turns.looked_at
region_loads: Final[Callable[[], Iterator[Load]]] = _turns.region_loads
LIMIT: Final[float] = _regions.LIMIT
HEAP: Final[str] = _regions.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38l: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

ANEW, GLANCE, SWEEP, SUM, TWO = range(5)
WHO: Final = {ANEW: "tested anew", GLANCE: "carried, glance", SWEEP: "carried, sweep", SUM: "no test, all queues", TWO: "no test, two queues or more"}
SAYS: Final = {"F": "in rotation", "S": "the smallest region first", "A": "the regions alone, in rotation", "B": "the regions alone, the smallest first"}
LOOKS: Final = {"each": 1, "fourth": 4, "last": 0}      # after so many solves, or only in the end
COLUMNS: Final = ("families", "two regions or more in the end", "looks", "only the test has the number, if one queue isn't read", "of these, families with two regions or more in the end", "more is read without the test",
                  "how far apart together in the end, with looks after each solve: with the test", "without it", "after each fourth: with the test", "after each fourth: without it", "one look: with the test", "one look: without it")

assert len(set(COLUMNS)) == len(COLUMNS)


def every(solves: int, credit: int) -> tuple[int, ...]:
    """The credit in parts of so many solves, and the rest"""
    return (*(min(solves, credit - k) for k in range(0, credit, solves)),) if solves else (credit,)


def published_right(family: Family, got: Answer, engine: str) -> bool:
    """What is published is the cut of what the looks have read. The answer says if some reading was wider than what was published before."""
    low, high, wider = *got.seen[0].own, False
    for seen in got.seen:
        wider |= seen.own[0] < low or high < seen.own[1]
        low, high = max(low, seen.own[0]), min(high, seen.own[1])
        if (seen.low, seen.high) != (low, high):
            fail(f"{[b.numbers() for b in family.blocks]}, {engine}: {low} to {high} was read until then; {seen}")
    return wider


def inside(one: tuple[int, int], other: tuple[int, int]) -> bool:
    return other[0] <= one[0] and one[1] <= other[1]


def work(got: Answer) -> tuple[object, ...]:
    """All but the limits"""
    return tuple((seen.probes, seen.left) for seen in got.seen), got.regions, got.paid


def told_by(shared: Program, title: str, how: str, asked: list[tuple[Family, int]], credit: list[int], budget: list[int], engine: str) -> str:
    """One row of the comparison. Its own copy of the program, since GHC writes its counts beside it"""
    with tempfile.TemporaryDirectory() as place:
        program = new_program(Path(shutil.copy(shared.path, place)), Path(place))
        return table_of(program, title, how, asked, credit, budget, engine)


def table_of(program: Program, title: str, how: str, asked: list[tuple[Family, int]], credit: list[int], budget: list[int], engine: str) -> str:
    table = Counter[str]()
    for at, (look, solves) in enumerate(LOOKS.items()):
        parts = [every(solves, c) for c in credit]
        printed = [side_by_side(program, [request(f"{engine} {who}", f, b, p, 0) for (f, _), b, p in zip(asked, budget, parts, strict=True)]) for who in WHO]
        for i, (family, many) in enumerate(asked):
            mine = [lines_of[i] for lines_of in printed]
            blocks = [b.numbers() for b in family.blocks]
            if not mine[ANEW] == mine[GLANCE] == mine[SWEEP]:
                fail(f"{blocks}, {engine}, {look}: {mine[ANEW]} is tested anew, and carried: {mine[GLANCE]}, {mine[SWEEP]}")
            tested, none, two = (answer(mine[who], len(parts[i]) + 1, True) for who in (ANEW, SUM, TWO))
            # The account from rows judges each look. The rarer looks are some of these.
            for got in (tested, none) if look == "each" else ():
                looked_at(family, got, engine)
            for got in (tested, none, two):
                published_right(family, got, engine)
            if not work(tested) == work(none) == work(two):
                fail(f"{blocks}, {engine}, {look}: not the same work")
            if not all(inside(b.own, a.own) and inside((b.low, b.high), (a.low, a.high)) for a, b in zip(tested.seen, none.seen, strict=True)):
                fail(f"{blocks}, {engine}, {look}: less is read without the test: {tested}, {none}")
            table[COLUMNS[6 + 2 * at]] += many * tested.end.width
            table[COLUMNS[7 + 2 * at]] += many * none.end.width
            if look == "each":
                only, more = (sum(a.own != b.own for a, b in zip(tested.seen, other.seen, strict=True)) for other in (two, none))
                split = len(tested.regions) > 1
                for name, amount in zip(COLUMNS, (1, split, len(tested.seen), only, only > 0 and split, more), strict=False):
                    table[name] += many * amount
    return " | ".join([title, how, SAYS[engine], *(str(table[c]) for c in COLUMNS)])


_rows = list[Callable[[], str]]()


def row_at(at: int) -> str:
    return _rows[at]()


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3823)
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in list(families_of_five(of_three))[::10]]
    kinds = [("five blocks on three bits", five), ("others", [(f, 1) for f in small(random.Random(33))]), ("two sides", [(f, 1) for f in two_sides(1500, rng)])]
    rows = list[tuple[str, str, list[tuple[Family, int]], list[int], list[int], str]]()
    lines = [f"compared: {len(five)} families of five blocks that stand for all {sum(m for _, m in five)} on three bits, {len(kinds[1][1])} others with up to 6 blocks, and {len(kinds[2][1])} with two sides of 2 to 5 blocks.",
             "Each with a credit and a budget that are cut at random, or with the whole credit and enough probes; looks after each solve, after each fourth one, and only in the end.",
             f"Each of these is answered in five ways: {'; '.join(WHO.values())}. The first three give the same lines. The others do the same work, and no reading of `{WHO[SUM]}` is wider than with the test.",
             "Looks are those after each solve.",
             " | ".join(["", "credit", "probes", *COLUMNS])]
    for title, asked in kinds:
        enough = [everything(f) + 1 for f, _ in asked]
        for how, credit, budget in (("whole", enough, enough), ("cut", [rng.randrange(c) for c in enough], [rng.randrange(1, 9) for _ in asked])):
            rows += [(title, how, asked, credit, budget, engine) for engine in SAYS]
    # One process for each row, since most of the time is this account's own. They are forked, so they have the rows already.
    _rows.extend(partial(told_by, program, *row) for row in rows)
    with ProcessPoolExecutor(3, get_context("fork")) as pool:
        lines += pool.map(row_at, range(len(rows)))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

@dataclass(frozen=True)
class Way:
    engine: str
    looks: int          # after so many solves, or 0: only in the end
    who: int

    @property
    def name(self) -> str:
        return f"{SAYS[self.engine.upper()]}, {f'a look after each {self.looks} solves' if self.looks > 1 else 'a look after each solve' if self.looks else 'one look in the end'}, {WHO[self.who]}"


WAYS: Final = tuple(Way(engine, looks, who) for engine, looks, whos in (("f", 1, (ANEW, GLANCE, SWEEP, SUM)), ("f", 16, (ANEW, GLANCE, SUM)), ("f", 0, (ANEW, GLANCE, SUM)), ("a", 1, (ANEW, GLANCE, SUM))) for who in whos)
LARGE: Final = (0, 3)                   # of CA37D's: one probe for each region; one to three, and a blocked region


def large() -> Iterator[Load]:
    yield from (item for i, item in enumerate(region_loads()) if i in LARGE)


def cases() -> Iterator[tuple[Load, Way]]:
    """And one large region. There the regions aren't asked alone, and all ways to read differ."""
    for item in large():
        yield from ((item, way) for way in WAYS)
    planes = next(earlier_loads())
    yield from ((planes, Way("f", looks, who)) for looks in (16, 0) for who in WHO)


def asked_of(item: Load, way: Way) -> str:
    """Credit and budget are one more than all pairs and triples. The client looks at its own limits after as many solves as there are further blocks."""
    enough = everything(item.family) + 1
    return request(f"{way.engine} {way.who}", item.family, enough, every(way.looks, used(item, way.engine.lower())), len(item.family.blocks) - 1)


_used = dict[tuple[str, str], int]()
_asks = list[Callable[[str], str]]()    # the program that is asked how many solves a request takes


def used(item: Load, engine: str) -> int:
    """All solves that the client pays, and one more. So there are no looks at a client that is done."""
    if (item.name, engine) not in _used:
        enough = everything(item.family) + 1
        line = _asks[-1](request(f"{engine} {ANEW}", item.family, enough, (enough,), len(item.family.blocks) - 1))
        _used[item.name, engine] = enough + 1 - answer(line, 2, False).end.left
    return _used[item.name, engine]


def ending(item: Load, way: Way, line: str) -> tuple[str, int, int]:
    """The published limits, the looks and the probes"""
    parts = every(way.looks, used(item, way.engine.lower()))
    end = answer(line, len(parts) + 1, False).end
    if not end.low <= item.union <= end.high:
        fail(f"{item.name}, {way.name}: {line}; the number is {item.union}")
    return f"{end.low}-{end.high}", len(parts) + 1, end.probes


def one_case(shared: Program, item: Load, way: Way, text: str, full: tuple[str, str]) -> str:
    with tempfile.TemporaryDirectory() as place:
        program = new_program(Path(shutil.copy(shared.path, place)), shared.mixes)
        line, ticks = program.work(text)
        # What the looks read, in the same way and with the test
        mine, test = (answer(program.ask([t], Path(place) / "one.tix")[0], len(every(way.looks, used(item, way.engine))) + 1, True).seen for t in full)
        changed = [(inside(a.own, b.own), inside(b.own, a.own)) for a, b in zip(mine, test, strict=True)]
        return " | ".join(map(str, [item.name, item.union, way.name, *ending(item, way, line), program.functions(ticks, "CA30R.Ledger")["look"], sum(not b for _, b in changed), sum(not a for a, _ in changed)]))


def counted(program: Program) -> list[str]:
    asked = [(item, way, asked_of(item, way), (asked_of(item, Way(way.engine.upper(), way.looks, way.who)), asked_of(item, Way(way.engine.upper(), way.looks, ANEW)))) for item, way in cases()]
    with ThreadPoolExecutor(3) as pool:
        rows = list(pool.map(lambda case: one_case(program, *case), asked))
    return ["what one request does. Credit and budget are enough for all pairs and triples; pairs that share nothing are found by position first",
            "cells: looked up in a ledger. tighter: looks that read more than with the test; wider: less",
            "request | the number | way | published | looks | probes | cells | tighter | wider", *rows]


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    _asks.append(lambda text: subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip())
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item, way in cases():
        text = asked_of(item, way)
        line = subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
        ending(item, way, line)
        plan.append((item.name, way.name, [text], [line]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, how, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, how].append(sample)
                    table.writerow([turn, name, how, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, how, requests, want in plan:
        runs: Sequence[Sample] = taken[name, how]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {how} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca38l"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca38l", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    program = new_program(root / "out" / "Main", root / "ca38l" / ".hpc")
    _asks.append(lambda text: program.ask([text], program.path.parent / "one.tix")[0])
    return program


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
