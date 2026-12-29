#!/usr/bin/env python3
"""Step CA33F: triples that can no longer help are dropped. The limits after each solve are compared with an account that lists
the rows of each block and with CA32R's client, the end is looked into, and what the program does is counted and timed
(doc/reports/REPORT-CA33F.md). Run by hand; the study's check covers agda/clients/CA33F and agda/test/refused/CA33F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33f/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33f/run.py record'         the same, but write agda/ca33f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33f/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from dataclasses import dataclass, replace
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33f" / "recorded.txt"
MALFORMED: Final = ("G", "G 0", "G 0 0 1 1 0 1 1 1 1 1 0", "G 0 0 1 1 0 2 1 1 1 1 0 0", "G 0 0 1 1 0 1 1 1 1 1 5 0", "G 0 0 1 1 0 1 1 1 1 1 0 0 7", "q 0 0 1 1 0 1 1 1 1 1 0 0")
NEVER: Final = 1_000_000     # more triples than any family here has: no look in the tail

def fail(message: str) -> NoReturn:
    sys.exit(f"ca33f: {message}")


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

    def everything(self) -> int:
        """Enough for all pairs and triples"""
        return comb(len(self.blocks), 2) + comb(len(self.blocks), 3)

    def text(self, asked: "Asked") -> str:
        numbers = [asked.audit, asked.group, asked.zeros, asked.upper_first, asked.period, len(asked.parts), *asked.parts, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())]
        return " ".join([asked.engine, *(str(int(n)) for n in numbers)])

    def named(self) -> tuple[Block, ...]:
        """A block's name counts from the newest one."""
        return tuple(reversed(self.blocks))


@dataclass(frozen=True)
class Asked:
    """`group` triples follow each look in the tail. CA32R's client has no such look."""
    engine: str
    group: int
    zeros: bool
    upper_first: bool
    period: int
    parts: tuple[int, ...]
    audit: bool = False

    def way(self) -> str:
        return CHOICES[self.engine.lower()] + (LOOKS[self.group] if self.engine.isupper() else ", CA32R")

    def title(self) -> str:
        return f"{self.way()} | {sum(self.parts)}"


CHOICES: Final = {"a": "all earlier", "g": "those that gain"}
LOOKS: Final = {0: ", each", 3: ", every 4", NEVER: ", none"}


def small(rng: random.Random) -> Iterator[Family]:
    # All triples of the blocks of two names with at most one condition that show the older name
    conditions: list[Fixed | Related] = [Fixed(x, b) for x in range(2) for b in range(2)]
    conditions += [Related(d, x, y) for x in range(2) for y in range(2) for d in (False, True)]
    ones = [Block(2, (1,), ()), *(Block(2, (1,), (c,)) for c in conditions)]
    for a, b, c in product(ones, repeat=3):
        yield Family(1, (a, b, c))

    def block(positions: int) -> Block:
        names = rng.randrange(1, 5)

        def condition() -> Fixed | Related:
            x, y = rng.randrange(names), rng.randrange(names)
            return Fixed(x, rng.randrange(2)) if rng.random() < .5 else Related(rng.random() < .5, x, y)

        return Block(names, tuple(rng.randrange(names) for _ in range(positions)), tuple(condition() for _ in range(rng.randrange(5))))

    for _ in range(3000):
        positions, size = rng.randrange(5), rng.randrange(7)
        yield Family(positions, tuple(block(positions) for _ in range(size)))

    # Large images over the same names, so that many triples share something. All names are shown.
    def said(width: int) -> Fixed | Related:
        x, y = rng.sample(range(width), 2)
        return Fixed(x, rng.randrange(2)) if rng.random() < .5 else Related(rng.random() < .5, x, y)

    for _ in range(3000):
        width, size = rng.randrange(3, 6), rng.randrange(4, 7)
        yield Family(width, tuple(Block(width, tuple(range(width)), tuple(said(width) for _ in range(rng.randrange(1, 4)))) for _ in range(size)))

    # More blocks, so that a choice of earlier ones is often larger than two
    for _ in range(1500):
        width, size = rng.randrange(4, 7), rng.randrange(5, 9)
        yield Family(width, tuple(Block(width, tuple(range(width)), tuple(said(width) for _ in range(rng.randrange(1, 4)))) for _ in range(size)))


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
    for part in ("src", "clients", "ca33f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca33f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca33f" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int


@dataclass(frozen=True)
class Answer:
    proved: int
    steps: tuple[Seen, ...]
    # Only if it was asked for: is the ledger at rest, and how many pairs are not solved
    rests: bool | None
    unsolved: int | None


def answer_of(line: str) -> Answer:
    proved, *numbers = [int(n) for n in line.split()]
    end = len(numbers) - len(numbers) % 4
    match numbers[end:]:
        case []:
            rests, unsolved = None, None
        case [r, u]:
            rests, unsolved = bool(r), u
        case _:
            fail(f"not an answer: {line}")
    return Answer(proved, tuple(Seen(*numbers[i:i + 4]) for i in range(0, end, 4)), rests, unsolved)


def fixed(block: Block) -> tuple[int | None, ...]:
    """The bit that the first condition of the form "is 0" or "is 1" gives to the name at each position"""
    return tuple(next((c.bit for c in block.says if isinstance(c, Fixed) and c.name == x), None) for x in block.selected)


def by_position(family: Family) -> frozenset[tuple[int, int]]:
    marks = [fixed(b) for b in family.named()]
    return frozenset((a, b) for a, b in combinations(range(len(marks)), 2) if any({p, q} == {0, 1} for p, q in zip(marks[a], marks[b], strict=True)))


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(33)))
    every = program.path.parent / "all.tix"
    unions, apart = list[int](), list[int]()
    for family in asked:
        unions.append(len(frozenset(row for b in family.blocks for row in b.tuples())))
        apart.append(len(by_position(family)))
    lines = [f"compared: {len(asked)} families of up to 8 blocks, after every number of solves, all with the pairs that differ by position",
             "paid: all solves together. The families with fewer and with more solves than CA32R's client, those that are at some allowance behind it and ahead of it,",
             "those whose upper limit is larger and smaller in the end, and those that are done without the number. These are all at rest, with every pair solved.",
             "rounds and checkpoints | way | paid | fewer | more | behind | ahead | larger | smaller | without the number"]
    for upper_first, period in ((False, 0), (True, 0), (True, 1)):
        title = f"{'the upper limit first' if upper_first else 'three rounds first'}, {'after each solve' if period else 'between the rounds'}"
        for choice in CHOICES:
            ways = [(choice, 0), *((choice.upper(), group) for group in LOOKS)]
            runs = {way: [answer_of(line) for line in program.ask([f.text(Asked(*way, True, upper_first, period, (1,) * f.everything(), True)) for f in asked], every)] for way in ways}
            for way in ways:
                name = f"{title} | {Asked(*way, True, upper_first, period, ()).way()}"
                amounts = Counter[str]()
                for family, union, zeros, found, before in zip(asked, unions, apart, runs[way], runs[ways[0]], strict=True):
                    steps, end, old = found.steps, found.steps[-1], before.steps[-1]
                    if found.proved != zeros or len(steps) != family.everything() + 1:
                        fail(f"{family}, {name}: {found}")
                    if any(not s.low <= union <= s.high or s.paid + s.left != k for k, s in enumerate(steps)) or any(s.low > t.low or s.high < t.high for s, t in zip(steps, steps[1:])):
                        fail(f"{family}, {name}: {steps}, and the number is {union}")
                    # Done, and the number isn't known: nothing promises more, and all pairs are solved.
                    if end.low < end.high and (not found.rests or found.unsolved):
                        fail(f"{family}, {name}: done, but not at rest: {found}")
                    if way[1] == NEVER and found != before:
                        fail(f"{family}, {name}: {found} isn't CA32R's {before}")
                    if choice == "a" and (end.low, end.high) != (old.low, old.high):
                        fail(f"{family}, {name}: {end} isn't CA32R's end {old}")
                    amounts["paid"] += end.paid
                    amounts["fewer"] += end.paid < old.paid
                    amounts["more"] += end.paid > old.paid
                    amounts["behind"] += any(s.low < t.low or s.high > t.high for s, t in zip(steps, before.steps, strict=True))
                    amounts["ahead"] += any(s.low > t.low or s.high < t.high for s, t in zip(steps, before.steps, strict=True))
                    amounts["larger"] += end.high > old.high
                    amounts["smaller"] += end.high < old.high
                    amounts["without"] += end.low < end.high
                lines.append(" | ".join([name, *(str(amounts[key]) for key in ("paid", "fewer", "more", "behind", "ahead", "larger", "smaller", "without"))]))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def alone(size: int) -> Family:
    """Of 10 bits, each block says that one of them is 1. So each two blocks share a half of each."""
    return Family(10, tuple(Block(10, tuple(range(10)), (Fixed(i, 1),)) for i in range(size)))


def ring(size: int) -> Family:
    """The path, and one more block in which the counting names are all equal. It shares one count with each end."""
    width, blocks = steps(size - 1)
    return Family(width, (*blocks, Block(width, tuple(range(width)), tuple(Related(False, 4 + k, 5 + k) for k in range(size - 2)))))


def plane(directions: int, bits: int, direction: int, number: int) -> Block:
    """Each direction has a coordinate of so many bits. This block shows all points with one number there."""
    width = directions * bits
    return Block(width, tuple(range(width)), tuple(Fixed(direction * bits + k, number >> k & 1) for k in range(bits)))


def cells(rows: int, columns: int) -> Family:
    """A table of 64 by 64. Some blocks show a row each, and then the others a column each."""
    return Family(12, (*(plane(2, 6, 1, i) for i in range(rows)), *(plane(2, 6, 0, i) for i in range(columns))))


def space(*numbers: int) -> Family:
    """16 by 16 by 16 points. Some blocks show a plane each, in three directions."""
    return Family(12, tuple(plane(3, 4, direction, i) for direction, number in enumerate(numbers) for i in range(number)))


def lines_of(bits: int, turns: int) -> Family:
    """A square with so many bits on each side. The blocks show its rows, its columns, and then for each turn all lines on which y is x with its bits turned round, xor a number."""
    width = 2 * bits
    turned = [Block(width, tuple(range(width)), tuple(Related(bool(number >> k & 1), bits + k, (k + turn) % bits) for k in range(bits))) for turn in range(turns) for number in range(1 << bits)]
    return Family(width, (*(plane(2, bits, direction, i) for direction in (1, 0) for i in range(1 << bits)), *turned))


def in_order() -> Family:
    """CA32R.Controls.in-order: with the wrong order of the questions this one falls behind."""
    def of(*says: Fixed | Related) -> Block:
        return Block(4, (3, 2, 1, 0), says)
    return Family(4, (of(Fixed(0, 0)), of(Fixed(3, 1), Fixed(1, 0)), of(Related(False, 0, 2)), of(Fixed(2, 1), Related(True, 1, 2)), of(Related(True, 1, 0), Fixed(3, 1)), of(Related(False, 3, 2))))


def loads() -> Iterator[Load]:
    yield Load("14 + 13 + 13 planes", space(14, 13, 13), 4096 - 2 * 3 * 3)
    yield Load("40 lines in five directions", lines_of(3, 3), 64)
    yield Load("40 blocks in a ring", ring(40), 16 * 40)
    yield Load("6 blocks that fell behind", in_order(), 14)
    yield Load("20 rows and 20 columns", cells(20, 20), 4096 - 44 ** 2)
    yield Load("10 blocks with one bit each", alone(10), 2 ** 10 - 1)


def asked_of(item: Load) -> list[Asked]:
    """With enough for all triples. A look at the limits after as many solves as there are further blocks"""
    one = len(item.family.blocks) - 1
    return [Asked(engine, group, True, True, one, (item.family.everything(),)) for choice in CHOICES for engine, group in ((choice, 0), *((choice.upper(), group) for group in LOOKS))]


def within(item: Load, asked: Asked, line: str) -> Answer:
    answer = answer_of(line)
    if any(not s.low <= item.union <= s.high for s in answer.steps):
        fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    return answer


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The upper limit first, the limits after as many solves as there are further blocks, and enough solves for all pairs and triples",
             "way: the choice, and how often there is a look in the tail. paid: pairs and triples; known after: solves after which the limits are those of the end;",
             "cells: looked up in the ledger; high: how often a high number of a triple is asked for; low: how often what is certain of one is; found: how often it is looked up if a triple has its answer;",
             "meet: steps along names in CA13H's store",
             "request | the number | way | allowed | proved | lower | upper | paid | known after | cells | high | low | found | meet"]
    for item in loads():
        for asked in asked_of(item):
            line, ticks = program.work(item.family.text(asked))
            answer = within(item, asked, line)
            end, ledger = answer.steps[-1], program.functions(ticks, "CA30R.Ledger")
            each = replace(asked, parts=(1,) * end.paid)
            known = next(s.paid for s in answer_of(program.ask([item.family.text(each)], program.path.parent / "steps.tix")[0]).steps if (s.low, s.high) == (end.low, end.high))
            lines.append(" | ".join([item.name, str(item.union), asked.title(), *map(str, [answer.proved, end.low, end.high, end.paid, known, ledger["look"], program.functions(ticks, "CA31D.Two")["possible"],
                                     ledger["certain"], program.functions(ticks, "CA31E.Resume")["answered"], program.functions(ticks, "CA13H.Store")["meet"]])]))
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
            request = item.family.text(asked)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            within(item, asked, answer)
            plan.append((item.name, asked.title(), [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way and allowance", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | allowed | requests | elapsed ms: median (range) | allocated MB | live MB")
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
