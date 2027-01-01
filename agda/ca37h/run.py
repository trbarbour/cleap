#!/usr/bin/env python3
"""Step CA37H: CA36S's client, where the work on the parts isn't left until somebody looks. After each look its limits and parts are compared with CA36S's client
as it is, and with an account from the rows of the blocks. What the program does is counted, timed, and its live data measured in runs of their own
(doc/reports/REPORT-CA37H.md). Run by hand; the study's check covers agda/clients/CA37H and agda/test/refused/CA37H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37h/run.py record'         the same, but write agda/ca37h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37h/run.py heap'           live data, with frequent full collections

The counting is GHC's own (`-fhpc`). The programs that are timed and measured are built apart, without it. The families and the account of the regions are those of
CA36S's run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from dataclasses import dataclass
from itertools import accumulate, batched
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37h" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("s", "s 1", "f 1 0 1", "s 1 0 1 0 1 1 1 0 0", "f 1 0 1 0 1 1 1 0 0 1", "l 1 0 1 0 1 1 1 0 0 1 5 5", "x 1 0 1 0 1 1 1 0 0 1 5", "w 1 0 1 0 1 1 1 1 0 1 5")

type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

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


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


class Asked(Protocol):
    def text(self, engine: str, family: Family, parts: Sequence[int]) -> str: ...


class Part(Protocol):
    @property
    def members(self) -> Members: ...


class Seen(Protocol):
    @property
    def low(self) -> int: ...
    @property
    def high(self) -> int: ...
    @property
    def probes(self) -> int: ...
    @property
    def left(self) -> int: ...
    @property
    def parts(self) -> frozenset[Part]: ...


class Answer(Protocol):
    @property
    def seen(self) -> tuple[Seen, ...]: ...
    @property
    def paid(self) -> tuple[Members, ...]: ...


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_kept = loaded("ca36s")

small: Final[Callable[[random.Random], Iterator[Family]]] = _kept.small
images: Final[Callable[[], dict[int, Block]]] = _kept.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _kept.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _kept.family_of
two_sides: Final[Callable[[int, random.Random], Iterator[Family]]] = _kept.two_sides
everything: Final[Callable[[Family], int]] = _kept.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _kept.side_by_side
twelve_regions: Final[Callable[[int, int], Load]] = _kept.twelve_regions
oldest_bridge: Final[Callable[[], Load]] = _kept.oldest_bridge
earlier_loads: Final[Callable[[], Iterator[Load]]] = _kept.earlier_loads
in_parts: Final[Callable[[int, random.Random], tuple[int, ...]]] = _kept.in_parts
solves_for: Final[Callable[[Family], int]] = _kept.solves_for
asked_as: Final[Callable[[int, int, bool], Asked]] = _kept.Asked
answer: Final[Callable[[str, int, bool], Answer]] = _kept.answer
looked_at: Final[Callable[[Family, Asked, Answer], None]] = _kept.looked_at     # the account: every member once, the regions, and all limits are right
new_program: Final[Callable[[Path, Path], Program]] = _kept.new_program
timed: Final[Callable[..., Sample]] = _kept.timed
spread: Final[Callable[[list[float]], str]] = _kept.spread
LIMIT: Final[float] = _kept.LIMIT
HEAP: Final[str] = _kept.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37h: {message}")


@dataclass(frozen=True)
class Way:
    """A letter of the program, and the interval: 0 for the solves 1, 3, 7, 15 and so on"""
    letter: str
    interval: int
    name: str

    def text(self, asked: Asked, family: Family, parts: Sequence[int], in_full: bool) -> str:
        return asked.text(f"{self.letter.upper() if in_full else self.letter} {self.interval}", family, parts)


LAZY: Final = Way("l", 1, "CA36S")
WAITING: Final = Way("w", 1, "waiting")
COMPARED: Final = (WAITING, Way("s", 1, ""), Way("s", 3, ""), Way("s", 0, ""), Way("f", 1, ""), Way("f", 3, ""), Way("f", 0, ""))


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "looks", "solves", "looks after a cut", "a cut between two looks", "families that end with two parts or more")


def events(got: Answer, looks: int) -> Iterator[tuple[str, int]]:
    many = [len(s.parts) for s in got.seen]
    yield "families", 1
    yield "looks", looks
    yield "solves", len(got.paid)
    yield "looks after a cut", sum(m > 1 for m in many)
    yield "a cut between two looks", sum(b > a for a, b in zip(many, many[1:], strict=False))
    yield COLUMNS[-1], int(many[-1] > 1)


def alike(program: Program, asked: Sequence[tuple[Family, int]], by_position: bool, rng: random.Random) -> Counter[str]:
    """Each way with a look after each solve, and with looks at places by chance. CA36S's client is compared with the account."""
    how = [asked_as(1, solves_for(f), by_position) for f, _ in asked]
    table = Counter[str]()
    singly = [(1,) * solves_for(f) for f, _ in asked]
    chunks = [in_parts(solves_for(f), rng) for f, _ in asked]

    def ask(way: Way, given: Sequence[Sequence[int]]) -> list[Answer]:
        lines = side_by_side(program, [way.text(h, f, p, True) for (f, _), h, p in zip(asked, how, given, strict=True)])
        return [answer(line, len(p), True) for line, p in zip(lines, given, strict=True)]
    first, second = ask(LAZY, singly), ask(LAZY, chunks)
    for (family, many), h, each, some, chunk in zip(asked, how, first, second, chunks, strict=True):
        looked_at(family, h, each)
        for place, s in zip(accumulate(chunk), some.seen, strict=True):
            if place and (s.low, s.high, s.probes, s.parts) != ((t := each.seen[place - 1]).low, t.high, t.probes, t.parts):
                fail(f"{family}, {h}: the credit in parts {chunk} gives {some}, and not {each}")
        for name, amount in events(some, len(chunk)):
            table[name] += many * amount
    for way in COMPARED:
        for given, want in ((singly, first), (chunks, second)):
            for (family, _), h, got, wanted in zip(asked, how, ask(way, given), want, strict=True):
                if got != wanted:
                    fail(f"{family}, {h}, {way}: {got}; CA36S has {wanted}")
    return table


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3719)
    of_three = list(shown)
    # Every fourth of the families that stand for all
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), 1) for chosen, _ in families_of_five(of_three)][::4]
    kinds = [("five blocks on three bits", five), ("others", [(f, 1) for f in small(random.Random(34))]), ("two sides", [(f, 1) for f in two_sides(1500, rng)])]
    lines = [f"compared: {len(five)} families of five blocks on three bits (every fourth of those that stand for all), {len(kinds[1][1])} others with up to 6 blocks, and {len(kinds[2][1])} with two sides",
             f"Each by CA36S's client and in {len(COMPARED)} ways here: never ahead, and shape or all limits after each solve, each third one, and the solves 1, 3, 7, 15",
             "Each with a look after each solve, and then with looks at places by chance. All limits, parts, probes, what is left and the questions that were paid are the same.",
             "CA36S's own answers are compared with the account from the rows. The table counts the looks at places by chance, once for all ways",
             " | ".join(["", "pairs by position first", *COLUMNS])]
    for title, asked in kinds:
        for by_position in (False, True):
            table = Counter[str]()
            for some in batched(asked, 5000):
                table.update(alike(program, some, by_position, rng))
            if not all(table[c] for c in COLUMNS):
                fail(f"the cases are too weak: {title}, {table}")
            lines.append(" | ".join([title, "yes" if by_position else "no", *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones. The looks are the same for all ways.

type Places = Callable[[int], tuple[int, ...]]


def at_the_end(used: int) -> tuple[int, ...]:
    return (used,)


def after_each(used: int) -> tuple[int, ...]:
    return (1,) * used


def after_hundred(used: int) -> tuple[int, ...]:
    return (*[100] * (used // 100), *([used % 100] if used % 100 else []))


def growing(used: int) -> tuple[int, ...]:
    """1, 2, 4, 8 and so on solves between two looks, and the rest"""
    parts, step = list[int](), 1
    while sum(parts) + step <= used:
        parts.append(step)
        step *= 2
    return (*parts, *([used - sum(parts)] if sum(parts) < used else []))


@dataclass(frozen=True)
class Case:
    item: Load
    by_position: bool
    looks: str
    places: Places

    @property
    def name(self) -> str:
        return f"{self.item.name} | {'by position' if self.by_position else 'by solves'} | {self.looks}"

    def asked(self) -> Asked:
        """The client looks at its own limits after as many solves as there are further blocks, as in CA36S."""
        return asked_as(len(self.item.family.blocks) - 1, everything(self.item.family), self.by_position)


END: Final = ("one in the end", at_the_end)
GROWING: Final = ("1, 2, 4, 8 .. solves apart", growing)


def cases() -> Iterator[Case]:
    twelve, planes = twelve_regions(0, 12), next(earlier_loads())
    for item, by_position, often in ((twelve, True, ("after each solve", after_each)), (oldest_bridge(), True, ("after each solve", after_each)),
                                     (twelve, False, ("each 100 solves", after_hundred)), (planes, True, ("each 100 solves", after_hundred))):
        for looks, places in (END, GROWING, often):
            yield Case(item, by_position, looks, places)


ENGINES: Final = (LAZY, Way("s", 1, "shape, each solve"), Way("s", 16, "shape, each 16"), Way("s", 0, "shape, doubled"), Way("f", 1, "all limits, each solve"), Way("f", 16, "all limits, each 16"), Way("f", 0, "all limits, doubled"))


def far_too_long(way: Way, solves: int) -> bool:
    """All limits after each of more than a thousand solves take minutes. These aren't counted. `measured` tries each once."""
    return way.letter == "f" and way.interval == 1 and solves > 1000


def credit(run: Callable[[str], str], case: Case) -> tuple[int, ...]:
    """All that the client can use, in parts"""
    enough = everything(case.item.family) + 1
    return case.places(enough - answer(run(LAZY.text(case.asked(), case.item.family, (enough,), False)), 1, False).seen[0].left)


def right(case: Case, line: str, looks: int) -> Answer:
    got = answer(line, looks, False)
    if any(not s.low <= case.item.union <= s.high for s in got.seen) or got.seen[-1].left:
        fail(f"{case.name}: {got}; the number is {case.item.union}")
    return got


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The client can use all its credit and has probes enough. All ways print the same",
             "cells: looked up in ledgers; of regions: limits that are worked out for one region; up to date: how often the parts are brought up to date ahead of a look",
             "request | pairs | looks | solves | number of looks | way | cells | of regions | up to date"]
    for case in cases():
        parts = credit(lambda text: program.ask([text], program.path.parent / "all.tix")[0], case)
        want: str | None = None
        for way in ENGINES:
            if far_too_long(way, sum(parts)):
                lines.append(f"{case.name} | {sum(parts)} | {len(parts)} | {way.name} | not counted")
                continue
            line, ticks = program.work(way.text(case.asked(), case.item.family, parts, False))
            right(case, line, len(parts))
            want = want or line
            if line != want:
                fail(f"{case.name}: {way.name} prints {line}, and not {want}")
            # No proof sees whether the program really works ahead (see `Done`).
            done = program.functions(ticks, "CA37H.Paced")
            for name, wanted in (("parts'45'done", way != LAZY), ("tallied", way.letter == "f")):
                if (done.get(name, 0) > 0) != wanted:
                    fail(f"{case.name}, {way.name}: {name} is entered {done.get(name, 0)} times")
            lines.append(" | ".join(map(str, [case.name, sum(parts), len(parts), way.name, program.functions(ticks, "CA30R.Ledger")["look"],
                                              program.functions(ticks, "CA36D.Regions")["limits'45'in"], program.functions(ticks, "CA37H.Paced").get("settled", 0)])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times, and in other runs live data

@dataclass(frozen=True)
class Plan:
    name: str
    way: str
    requests: list[str]
    want: list[str]
    slow: bool


def planned(program: Path) -> Iterator[Plan]:
    def run(text: str) -> str:
        return subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
    yield Plan("start and stop | - | -", "-", [], [], False)
    for case in cases():
        parts = credit(run, case)
        lines = {way: way.text(case.asked(), case.item.family, parts, False) for way in ENGINES}
        want = run(lines[LAZY])
        right(case, want, len(parts))
        yield from (Plan(case.name, way.name, [line], [want], far_too_long(way, sum(parts))) for way, line in lines.items())


def ends_in_time(program: Path, plan: Plan) -> bool:
    try:
        got = subprocess.run([str(program)], input=plan.requests[0], capture_output=True, text=True, timeout=LIMIT).stdout.strip()
    except subprocess.TimeoutExpired:
        return False
    if got != plan.want[0]:
        fail(f"{plan.name}, {plan.way}: {got}; expected {plan.want[0]}")
    return True


def measured(program: Path, rounds: int, raw: Path) -> None:
    every = list(planned(program))
    plan = [x for x in every if not x.slow]
    taken: dict[tuple[str, str], list[Sample]] = {(x.name, x.way): [] for x in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 11 % len(plan)
            for x in plan[shift:] + plan[:shift]:
                sample = timed(program, x.requests, x.want)
                if turn:
                    taken[x.name, x.way].append(sample)
                    table.writerow([turn, x.name, x.way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"times: the whole process, reading and printing included. Limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved")
    print(f"All limits after each of more than 1000 solves: one run each, after the rounds, and stopped after {LIMIT:.0f} s if it hadn't ended")
    print("request | pairs | looks | way | elapsed ms: median (range) | allocated MB")
    for x in every:
        if x.slow:
            print(f"{x.name} | {x.way} | {'one run, which ended in time' if ends_in_time(program, x) else 'stopped'} | -")
        else:
            samples = taken[x.name, x.way]
            print(f"{x.name} | {x.way} | {spread([s.elapsed for s in samples])} | {statistics.median(s.allocated for s in samples):.2f}")


def heaps(program: Path) -> None:
    print("live data in runs of their own, three for each: -G1 -A64k -F0.1, so all data are collected very often, to the end. The largest seen, in MB")
    print("All limits after each of more than 1000 solves are left out, since they take minutes")
    print("request | pairs | looks | way | live MB, least and most of three")
    for x in planned(program):
        if not x.slow:
            seen = [timed(program, x.requests, x.want, "-G1", "-A64k", "-F0.1").live for _ in range(3)]
            print(f"{x.name} | {x.way} | {min(seen):.2f}-{max(seen):.2f}", flush=True)


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca37h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca37h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca37h" / ".hpc")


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
        case ["heap"]:
            with tempfile.TemporaryDirectory() as name:
                heaps(build(Path(name), "-rtsopts").path)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
