#!/usr/bin/env python3
"""Step CA36S: CA36D's limits by region, kept in parts while the solves come in. After each solve they are compared with fresh readings of the same ledger, and the
parts with an account from the rows of the blocks. What the program does is counted and timed (doc/reports/REPORT-CA36S.md). Run by hand; the study's check covers
agda/clients/CA36S and agda/test/refused/CA36S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36s/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36s/run.py record'         the same, but write agda/ca36s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36s/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families, the larger requests and the account of the regions are those of
CA36D's run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from itertools import accumulate, batched, pairwise
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36s" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("k", "k 0", "k 0 1", "k 0 1 0", "k 0 1 0 1 1 1 0 0", "k 0 1 0 1 1 1 0 0 1", "k 0 1 0 1 1 1 0 0 1 5 5", "x 0 1 0 1 1 1 0 0 1 5", "k 0 1 0 1 1 1 1 0 1 5")

type Row = tuple[int, ...]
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


class Truth(Protocol):
    @property
    def images(self) -> tuple[frozenset[Row], ...]: ...
    @property
    def apart(self) -> frozenset[frozenset[int]]: ...       # pairs that fix different bits at one position


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_regions = loaded("ca36d")

small: Final[Callable[[random.Random], Iterator[Family]]] = _regions.small
images: Final[Callable[[], dict[int, Block]]] = _regions.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _regions.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _regions.family_of
two_sides: Final[Callable[[int, random.Random], Iterator[Family]]] = _regions.two_sides
load: Final[Callable[[str, Family, tuple[int, ...], int], Load]] = _regions.load
everything: Final[Callable[[Family], int]] = _regions.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _regions.side_by_side
twelve_regions: Final[Callable[[int, int], Load]] = _regions.side_by_side_regions
with_a_bridge: Final[Callable[[], Load]] = _regions.with_a_bridge
earlier_loads: Final[Callable[[], Iterator[Load]]] = _regions.earlier_loads
in_parts: Final[Callable[[int, random.Random], tuple[int, ...]]] = _regions.in_parts
truth: Final[Callable[[Family], Truth]] = _regions.truth
regions_of: Final[Callable[[Truth, Iterable[Members]], set[frozenset[int]]]] = _regions.regions_of
new_program: Final[Callable[[Path, Path], Program]] = _regions.new_program
timed: Final[Callable[..., Sample]] = _regions.timed
spread: Final[Callable[[list[float]], str]] = _regions.spread
LIMIT: Final[float] = _regions.LIMIT
HEAP: Final[str] = _regions.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36s: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is asked, and what is printed

@dataclass(frozen=True)
class Asked:
    """How a client is run: how many solves lie between two looks at its own limits, the budget for probes, and whether pairs are tested by position first"""
    period: int
    budget: int
    by_position: bool

    def text(self, engine: str, family: Family, parts: Sequence[int]) -> str:
        return " ".join([engine, *map(str, (self.period, self.budget, int(self.by_position), family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()), len(parts), *parts))])


@dataclass(frozen=True)
class Part:
    regions: int
    low: int
    high: int
    members: Members


@dataclass(frozen=True)
class Seen:
    """After a part of the credit: the limits by region, the probes, what is left, and the parts if they were asked for"""
    low: int
    high: int
    probes: int
    left: int
    parts: frozenset[Part]


@dataclass(frozen=True)
class Answer:
    seen: tuple[Seen, ...]
    paid: tuple[Members, ...]       # the earliest first, if they were asked for


def answer(line: str, looks: int, in_full: bool) -> Answer:
    """in_full: as for F, K and J"""
    numbers = iter([int(n) for n in line.split()])

    def some(many: int) -> tuple[int, ...]:
        return tuple(next(numbers) for _ in range(many))

    def parts() -> frozenset[Part]:
        many = next(numbers)
        read = frozenset(Part(next(numbers), next(numbers), next(numbers), tuple(sorted(some(next(numbers))))) for _ in range(many))
        if len(read) != many:
            fail(f"a part is there twice: {line}")
        return frozenset(p for p in read if p.members)      # with no block at all there is one empty part
    seen = tuple(Seen(next(numbers), next(numbers), next(numbers), next(numbers), parts() if in_full else frozenset()) for _ in range(looks))
    paid = tuple(some(2 + next(numbers)) for _ in range(next(numbers))) if in_full else ()
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return Answer(seen, paid)


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "looks", "solves", "a part is cut in two", "parts that a solve is about", "parts that it isn't about", "families that end with two parts or more")


@dataclass(frozen=True)
class OnlyImages:
    """What the account knows of the blocks if no pair is tested by position"""
    images: tuple[frozenset[Row], ...]
    apart: frozenset[frozenset[int]] = frozenset()


def solves_for(family: Family) -> int:
    """Enough for all pairs and triples, and one at least"""
    return max(1, everything(family))


def without_positions(of: Truth) -> Truth:
    return OnlyImages(of.images)


def looked_at(family: Family, asked: Asked, got: Answer) -> None:
    """Each member is in one part, the parts are the regions of the account, and all limits are right"""
    of = truth(family)
    union = len(frozenset[Row]().union(*of.images))

    def wrong(what: str) -> NoReturn:
        fail(f"{family}, {asked}: {what}; {got}")
    known = of if asked.by_position else without_positions(of)
    for turn, s in enumerate(got.seen, 1):
        if sorted(m for p in s.parts for m in p.members) != list(range(len(of.images))):
            wrong("a member isn't in exactly one part")
        paid = got.paid[:turn - s.left]
        if {frozenset(p.members) for p in s.parts} != (want := regions_of(known, paid)) or any(p.regions != 1 for p in s.parts):
            wrong(f"after {turn} solves the regions are {want}")
        if not s.low <= union <= s.high:
            wrong(f"the number is {union}")
        for p in s.parts:
            if not p.low <= len(frozenset[Row]().union(*(of.images[m] for m in p.members))) <= p.high:
                wrong(f"the limits of {p} are wrong")


def events(got: Answer) -> Iterator[tuple[str, int]]:
    yield "families", 1
    yield "looks", len(got.seen)
    yield "solves", len(got.paid)
    yield COLUMNS[-1], int(len(got.seen[-1].parts) > 1)
    for question, (old, new) in zip(got.paid[1:], pairwise(got.seen), strict=False):
        about = [p for p in old.parts if set(question) <= set(p.members)]
        if len(about) != 1:
            fail(f"{question} isn't about one part: {old}")
        yield "parts that a solve is about", 1
        yield "parts that it isn't about", len(old.parts) - 1
        yield "a part is cut in two", len(new.parts) - len(old.parts)
        if not 0 <= len(new.parts) - len(old.parts) <= 1 or not old.parts - set(about) <= new.parts:
            fail(f"{question} changes another part, or gives more than two: {old}, {new}")


def alike(program: Program, asked: Sequence[tuple[Family, int]], period: int, by_position: bool, rng: random.Random) -> Counter[str]:
    how = [Asked(period, solves_for(f), by_position) for f, _ in asked]
    singly = [(1,) * solves_for(f) for f, _ in asked]
    chunks = [in_parts(solves_for(f), rng) for f, _ in asked]

    def ask(engine: str, given: Sequence[Sequence[int]]) -> list[Answer]:
        lines = side_by_side(program, [h.text(engine, f, p) for (f, _), h, p in zip(asked, how, given, strict=True)])
        return [answer(line, len(p), True) for line, p in zip(lines, given, strict=True)]
    table = Counter[str]()
    for (family, many), h, got, both, other, chunk, cut in zip(asked, how, ask("K", singly), ask("J", singly), ask("F", singly), chunks, ask("J", chunks), strict=True):
        if not got == both == other:
            fail(f"{family}, {h}: parts kept {got}, both kept {both}, afresh {other}")
        looked_at(family, h, got)
        for place, s in zip(accumulate(chunk), cut.seen, strict=True):
            if place and (s.low, s.high, s.probes, s.parts) != ((t := got.seen[place - 1]).low, t.high, t.probes, t.parts):
                fail(f"{family}, {h}: the credit in parts {chunk} gives {cut}, and not {got}")
        for name, amount in events(got):
            table[name] += many * amount
    return table


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3619)
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in families_of_five(of_three)]
    kinds = [("five blocks on three bits", five), ("others", [(f, 1) for f in small(random.Random(34))]), ("two sides", [(f, 1) for f in two_sides(1500, rng)])]
    lines = [f"compared after each solve: {len(five)} families of five blocks that stand for all {sum(m for _, m in five)} on three bits, {len(kinds[1][1])} others with up to 6 blocks, and {len(kinds[2][1])} with two sides of 2 to 5 blocks.",
             "Each with all solves and probes that it can use, one at a time. A fresh reading of the ledger has the same limits, the same regions and the same limits for each one, every time",
             "Then the same credit in parts by chance. All limits and parts are as with single solves at the same place",
             "What a solve is about is counted from the second one on, since the parts before it are known then",
             " | ".join(["", "pairs by position first", "looks at its own limits", *COLUMNS])]
    for title, asked in kinds:
        for by_position in (False, True):
            for period in (0, 1):
                table = Counter[str]()
                for some in batched(asked, 5000):
                    table.update(alike(program, some, period, by_position, rng))
                lines.append(" | ".join([title, "yes" if by_position else "no", "after each solve" if period else "between the rounds", *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones. The numbers are worked out by hand, not from rows.

def oldest_bridge() -> Load:
    """The twelve regions and the block in two of them, which is now the oldest one. So its pairs are asked last."""
    late = with_a_bridge()
    blocks = (late.family.blocks[-1], *late.family.blocks[:-1])
    return load("the same twelve, and the oldest block is in two of them", family_of(late.family.positions, blocks), (0,) * len(blocks), late.union)


@dataclass(frozen=True)
class Case:
    item: Load
    by_position: bool
    every: int | None       # so many solves between two looks at the limits by region, or one look in the end

    @property
    def name(self) -> str:
        look = "one look in the end" if self.every is None else "a look after each solve" if self.every == 1 else f"a look after {self.every} solves"
        return f"{self.item.name} | {'by position' if self.by_position else 'by solves'} | {look}"

    def asked(self) -> Asked:
        """The client looks at its own limits after as many solves as there are further blocks, as in CA36D."""
        return Asked(len(self.item.family.blocks) - 1, everything(self.item.family), self.by_position)


def cases() -> Iterator[Case]:
    twelve, newest, oldest = twelve_regions(0, 12), with_a_bridge(), oldest_bridge()
    for item in (twelve, newest, oldest):
        yield Case(item, True, 1)
    for item in (twelve, newest, oldest):
        yield Case(item, False, 100)
    yield Case(twelve, True, None)
    yield Case(twelve, False, None)
    yield Case(twelve_regions(1, 12), True, 1)
    planes = next(earlier_loads())
    yield Case(planes, True, 100)
    yield Case(planes, True, None)


ENGINES: Final = {"o": "own limits", "f": "afresh", "k": "parts kept", "j": "both kept"}


def looks(run: Callable[[str], str], case: Case) -> tuple[int, ...]:
    """The credit in parts: all that the client can use"""
    enough = everything(case.item.family) + 1
    used = enough - answer(run(case.asked().text("f", case.item.family, (enough,))), 1, False).seen[0].left
    if case.every is None:
        return (used,)
    return (*[case.every] * (used // case.every), *([used % case.every] if used % case.every else []))


def ending(case: Case, got: Answer) -> Seen:
    """No look says something wrong, and the limits get closer."""
    union = case.item.union
    if any(not s.low <= union <= s.high for s in got.seen) or got.seen[-1].left:
        fail(f"{case.name}: {got}; the number is {union}")
    return got.seen[-1]


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The client can use all its credit and has probes enough. The solves that find an empty pair by position aren't counted",
             "own limits: only those of the client, without regions. cells: looked up in ledgers; of regions: limits that are worked out for one region; renamed: thirds that are copied into the ledger of a region",
             "request | pairs | looks | limits | solves | probes | number of looks | way | parts in the end | cells | of regions | renamed"]

    def alone(text: str) -> str:
        return program.ask([text], program.path.parent / "all.tix")[0]
    for case in cases():
        parts = looks(alone, case)
        seen = dict[str, Answer]()
        for engine, says in ENGINES.items():
            line, ticks = program.work(case.asked().text(engine, case.item.family, parts))
            seen[engine] = answer(line, len(parts), False)
            end = ending(case, seen[engine])
            full = None if engine == "o" else answer(alone(case.asked().text(engine.upper(), case.item.family, (sum(parts),))), 1, True)
            regions = program.functions(ticks, "CA36D.Regions")
            lines.append(" | ".join(map(str, [case.name, f"{end.low}-{end.high}", sum(parts), end.probes, len(parts), says, len(full.seen[0].parts) if full else "-",
                                              program.functions(ticks, "CA30R.Ledger")["look"], regions["limits'45'in"], regions["renamed"]])))
        if not seen["f"] == seen["k"] == seen["j"]:
            fail(f"{case.name}: the ways differ")
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop | - | -", "-", [], [])]

    def run(text: str) -> str:
        return subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
    for case in cases():
        parts = looks(run, case)
        answers = dict[str, str]()
        for engine, says in ENGINES.items():
            text = case.asked().text(engine, case.item.family, parts)
            line = run(text)
            ending(case, answer(line, len(parts), False))
            answers[engine] = line
            plan.append((case.name, says, [text], [line]))
        if not answers["f"] == answers["k"] == answers["j"]:
            fail(f"{case.name}: the ways differ")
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
    print("request | pairs | looks | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, how, requests, want in plan:
        runs: Sequence[Sample] = taken[name, how]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {how} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca36s"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca36s", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca36s" / ".hpc")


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
