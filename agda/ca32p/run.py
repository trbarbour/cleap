#!/usr/bin/env python3
"""Step CA32P: one question about four blocks together, when CA31R's client can't decide. The limits and what is left are compared with
an account that lists the rows of each block, and what the program does is counted and timed, also against a table of all rows
(doc/reports/REPORT-CA32P.md). Run by hand; the study's check covers agda/clients/CA32P and agda/test/refused/CA32P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32p/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32p/run.py record'         the same, but write agda/ca32p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32p/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The program that is timed is
built apart, without it. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from ast import literal_eval
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca32p" / "recorded.txt"
MALFORMED: Final = ("e", "e 10 0", "e 10 0 1 0 3", "e 10 0 1 0 4 0 0 0 0 0 0 0", "e 10 0 1 0 4 0 0 0 0 0 0 0 0 0", "t 0 1 0", "q 10 0 1 0 4 0 0 0 0 0 0 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32p: {message}")


type Row = tuple[int, ...]


@dataclass(frozen=True)
class Fixed:
    """The name has this bit. A name is counted from the newest one, which is 0."""
    name: int
    bit: int

    def numbers(self) -> list[int]:
        return [self.bit, self.name]

    def holds(self, row: Row) -> bool:
        return row[self.name] == self.bit


@dataclass(frozen=True)
class Related:
    """The two names have the same bit, or different ones."""
    differ: bool
    left: int
    right: int

    def numbers(self) -> list[int]:
        return [2 + self.differ, self.left, self.right]

    def holds(self, row: Row) -> bool:
        return (row[self.left] != row[self.right]) == self.differ


@dataclass(frozen=True)
class Block:
    names: int
    selected: tuple[int, ...]
    says: tuple[Fixed | Related, ...]

    def numbers(self) -> list[int]:
        return [self.names, *self.selected, len(self.says), *(n for c in self.says for n in c.numbers())]

    def tuples(self) -> frozenset[Row]:
        """From all rows of the block"""
        return frozenset(tuple(row[x] for x in self.selected) for row in product((0, 1), repeat=self.names) if all(c.holds(row) for c in self.says))


@dataclass(frozen=True)
class Family:
    """The blocks in order"""
    positions: int
    blocks: tuple[Block, ...]

    def __post_init__(self) -> None:
        if any(len(b.selected) != self.positions for b in self.blocks):
            raise ValueError("the blocks aren't aligned")

    def text(self, *asked: int | str) -> str:
        return " ".join(map(str, [*asked, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())]))


def small(rng: random.Random) -> Iterator[Family]:
    """Four blocks each: with few names of which some are shown, and with three to five names that are all shown"""
    def condition(width: int) -> Fixed | Related:
        x, y = rng.randrange(width), rng.randrange(width)
        return Fixed(x, rng.randrange(2)) if x == y or rng.random() < .5 else Related(rng.random() < .5, x, y)

    def block(positions: int) -> Block:
        names = rng.randrange(1, 5)
        return Block(names, tuple(rng.randrange(names) for _ in range(positions)), tuple(condition(names) for _ in range(rng.randrange(4))))

    for _ in range(2000):
        positions = rng.randrange(5)
        yield Family(positions, tuple(block(positions) for _ in range(4)))
    for _ in range(6000):
        width = rng.randrange(3, 6)
        yield Family(width, tuple(Block(width, tuple(range(width)), tuple(condition(width) for _ in range(rng.randrange(1, 4)))) for _ in range(4)))


# ---------------------------------------------------------------------------------------------------------------------
# The program, and what one run of it does

@dataclass(frozen=True)
class Program:
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.path)], input="\n".join(requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "HPCTIXFILE": str(counts)}, cwd=self.path.parent)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        answers = done.stdout.splitlines()
        if len(answers) != len(requests):
            fail(f"{len(requests)} requests, {len(answers)} lines")
        return answers

    def functions(self, counts: str, module: str) -> dict[str, int]:
        """How often each function of the generated module was entered."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.mixes / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        entered = Counter[str]()
        for box, n in zip(boxes, ticks[2].split(","), strict=True):
            if found := re.fullmatch(r'''TopLevelBox \["(?:du|d)_([\w']+?)_\d+"\]''', box):
                entered[found[1]] += int(n)
        return entered

    def work(self, request: str) -> tuple[str, str]:
        counts = self.path.parent / "one.tix"
        answer = self.ask([request], counts)[0]
        return answer, counts.read_text()


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca32p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca32p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca32p" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Ends:
    """The client's limits and what it leaves, and the same after the way out"""
    low: int
    high: int
    left: int
    last_low: int
    last_high: int
    last_left: int
    spare: int


def ends_of(line: str) -> Ends:
    return Ends(*(int(n) for n in line.split()))


def sums(odd: bool, free: int) -> Family:
    """The two families of CA31D.Controls, with some more names that are shown and that nothing is said of"""
    width = 3 + free
    return Family(width, tuple(Block(width, tuple(range(width)), (says,)) for says in (Fixed(2, 1), Related(True, 2, 1), Related(True, 1, 0), Fixed(0, int(not odd)))))


def alone(free: int) -> Family:
    """Each of four blocks says that one bit is 1. Some more names are shown."""
    width = 4 + free
    return Family(width, tuple(Block(width, tuple(range(width)), (Fixed(i, 1),)) for i in range(4)))


GIVEN: Final = (0, 3, 6, 8, 10)


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(43)))
    every = program.path.parent / "all.tix"
    amounts = Counter[str]()
    images = [[b.tuples() for b in f.blocks] for f in asked]
    unions = [len(frozenset[Row]().union(*sets)) for sets in images]
    if [int(line) for line in program.ask([f.text("t") for f in asked], every)] != unions:
        fail("the table of all rows has another number")
    for given, more, spare in product(GIVEN, (0, 4, 10), (0, 1, 2)):
        lines = program.ask([f.text("e", given, more, spare) for f in asked], every)
        if more != 10 and spare:
            where = f"{given} solves and {more} more, a question for the four"
        elif spare == 1:
            where = f"{given} solves and 10 more, a question for the four"
        else:
            where = ""
        for family, sets, union, line in zip(asked, images, unions, lines, strict=True):
            e = ends_of(line)
            total, known = e.left + more, e.low == e.high
            triples = [len(a & b & c) for a, b, c in combinations(sets, 3)]
            used = spare - e.spare
            if not (e.low <= e.last_low <= union <= e.last_high <= e.high and 0 <= e.last_left <= total and used in (0, 1)):
                fail(f"{family}, {given}, {more}, {spare}: {e}")
            if (known or not spare) and (e.last_low, e.last_high, e.last_left, used) != (e.low, e.high, total, 0):
                fail(f"{family}, {given}, {more}, {spare}: something is used up, {e}")
            if used and (e.last_low != e.last_high or 0 in triples):
                fail(f"{family}, {given}, {more}, {spare}: a question for the four was wasted, {e}")
            if spare and total >= 10 and e.last_low != e.last_high:
                fail(f"{family}, {given}, {more}, {spare}: ten solves and a question aren't enough, {e}")
            if where and spare == 1:
                amounts[f"{where}: the client knows the number"] += known
                amounts[f"{where}: the number is known in the end"] += e.last_low == e.last_high
                amounts[f"{where}: the four were asked for"] += used
                amounts[f"{where}: known without asking for the four"] += not known and e.last_low == e.last_high and not used
                amounts[f"{where}: solves in the way out"] += total - e.last_left
        amounts["requests"] += len(asked)
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of four blocks", *(f"{name}: {amount}" for name, amount in amounts.items()), f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int


def loads() -> Iterator[Load]:
    for free in (0, 5, 9, 13, 60):
        shown = f"{free} more bits"
        yield Load(f"even sums, {shown}", sums(False, free), 7 * 2 ** free)
        yield Load(f"odd sums, {shown}", sums(True, free), 8 * 2 ** free)
        yield Load(f"one of four bits, {shown}", alone(free), 15 * 2 ** free)


type Asked = tuple[int | str, ...]


def asked_of(item: Load) -> list[Asked]:
    """The client alone, with the way out, and the table for up to 16 bits"""
    return [("e", 10, 0, 0), ("e", 10, 0, 1), *([("t",)] if item.family.positions < 17 else [])]


def title(asked: Asked) -> str:
    return "table of all rows" if asked[0] == "t" else ("the client" if asked[3] == 0 else "with the way out")


def within(item: Load, asked: Asked, line: str) -> tuple[int, int]:
    low, high = (int(line), int(line)) if asked[0] == "t" else (ends_of(line).last_low, ends_of(line).last_high)
    if not low <= item.union <= high or asked[-1] in (1, "t") and low != high:
        fail(f"{item.name}, {title(asked)}: {line}; the number is {item.union}")
    return low, high


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The client has ten solves, and the way out one question for the four and no more solves",
             "blocks: how many were numbered, with the four single ones; rows: marked in the table; meet: steps along names in CA13H's store",
             "request | the number | way | lower | upper | solves left | questions left | blocks | rows | meet"]
    for item in loads():
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(*asked))
            low, high = within(item, asked, answer)
            rest = ["-", "-"] if asked[0] == "t" else [str(ends_of(answer).last_left), str(ends_of(answer).spare)]
            lines.append(" | ".join([item.name, str(item.union), title(asked), str(low), str(high), *rest, str(program.functions(ticks, "CA27F.Union")["tuples"]),
                                     str(sum(len(b.tuples()) for b in item.family.blocks) if asked[0] == "t" else 0), str(program.functions(ticks, "CA13H.Store")["meet"])]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"


@dataclass(frozen=True)
class Sample:
    elapsed: float
    allocated: float
    live: float


def timed(program: Path, requests: list[str], want: list[str], *options: str) -> Sample:
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input="\n".join(requests),
                              capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or done.stdout.splitlines() != want:
            fail(f"{requests[0]}: the timed program stopped or prints something else: {done.stderr}")
        table: dict[str, str] = dict(literal_eval("\n".join(numbers.read_text().splitlines()[1:])))
    return Sample(1000 * float(table["total_wall_seconds"]), int(table["bytes allocated"]) / 1e6, int(table["max_bytes_used"]) / 1e6)


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.2f} ({min(values):.2f}-{max(values):.2f})"


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "- | -", [], [])]
    for item in loads():
        for asked in asked_of(item):
            request = item.family.text(*asked)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            within(item, asked, answer)
            plan.append((item.name, title(asked), [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "engine and parts", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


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
