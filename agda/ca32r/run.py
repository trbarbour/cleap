#!/usr/bin/env python3
"""Step CA32R: pairs proved to be apart, together with the upper limit from many earlier blocks. The limits after each solve are
compared with an account that lists the rows of each block, and what the program does is counted and timed
(doc/reports/REPORT-CA32R.md). Run by hand; the study's check covers agda/clients/CA32R and agda/test/refused/CA32R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32r/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32r/run.py record'         the same, but write agda/ca32r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32r/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca32r" / "recorded.txt"
MALFORMED: Final = ("g", "g 0", "g 1 1 0 1 1 1 1 1 0", "g 1 1 0 2 1 1 1 1 0 0", "g 1 1 0 1 1 1 1 1 5 0", "g 1 1 0 1 1 1 1 1 0 0 7", "q 1 1 0 1 1 1 1 1 0 0")

def fail(message: str) -> NoReturn:
    sys.exit(f"ca32r: {message}")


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
        numbers = [asked.zeros, asked.upper_first, asked.period, len(asked.parts), *asked.parts, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())]
        return " ".join([asked.engine, *(str(int(n)) for n in numbers)])

    def named(self) -> tuple[Block, ...]:
        """A block's name counts from the newest one."""
        return tuple(reversed(self.blocks))


@dataclass(frozen=True)
class Asked:
    engine: str
    zeros: bool
    upper_first: bool
    period: int
    parts: tuple[int, ...]

    def title(self) -> str:
        return f"{WAYS[self.engine]}{', zeros' if self.zeros else ''} | {sum(self.parts)}"


WAYS: Final = {"r": "CA31R", "a": "all earlier", "g": "those that gain"}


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
    for part in ("src", "clients", "ca32r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca32r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca32r" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int


def seen_after(line: str) -> tuple[int, list[Seen]]:
    """How many pairs have a proof, and then each part"""
    proved, *numbers = [int(n) for n in line.split()]
    return proved, [Seen(*numbers[i:i + 4]) for i in range(0, len(numbers), 4)]


def fixed(block: Block) -> tuple[int | None, ...]:
    """The bit that the first condition of the form "is 0" or "is 1" gives to the name at each position"""
    return tuple(next((c.bit for c in block.says if isinstance(c, Fixed) and c.name == x), None) for x in block.selected)


def by_position(family: Family) -> frozenset[tuple[int, int]]:
    marks = [fixed(b) for b in family.named()]
    return frozenset((a, b) for a, b in combinations(range(len(marks)), 2) if any({p, q} == {0, 1} for p, q in zip(marks[a], marks[b], strict=True)))


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(33)))
    every = program.path.parent / "all.tix"
    amounts = Counter[str]()
    unions, apart, often = list[int](), list[int](), list[int]()
    for family in asked:
        shown = Counter(row for b in family.blocks for row in b.tuples())
        unions.append(len(shown))
        often.append(max(shown.values(), default=0))
        apart.append(len(by_position(family)))
    amounts["families"] = len(asked)
    for upper_first, period in ((False, 0), (True, 0), (True, 1)):
        runs = {(engine, zeros): [seen_after(line) for line in program.ask([f.text(Asked(engine, zeros, upper_first, period, (1,) * f.everything())) for f in asked], every)]
                for zeros in (False, True) for engine in WAYS}
        title = f"{'the upper limit first' if upper_first else 'three rounds first'}, looks {'after each solve' if period else 'between the rounds'}"
        for i, family in enumerate(asked):
            for (engine, zeros), found in runs.items():
                proved, steps = found[i]
                name = f"{title}: {WAYS[engine]}{', zeros' if zeros else ''}"
                if proved != (apart[i] if zeros else 0) or len(steps) != family.everything() + 1:
                    fail(f"{family}, {name}: {proved}, {steps}")
                if any(not s.low <= unions[i] <= s.high or s.paid + s.left != k for k, s in enumerate(steps)) or any(s.low > t.low or s.high < t.high for s, t in zip(steps, steps[1:])):
                    fail(f"{family}, {name}: {steps}, and the number is {unions[i]}")
                if engine != "r":
                    if any(s.low > t.low or s.high < t.high for s, t in zip(runs["r", zeros][i][1], steps, strict=True)):
                        fail(f"{family}, {name}: {steps} is behind CA31R's {runs['r', zeros][i][1]}")
                    if often[i] <= 3 and steps[-1].high > unions[i]:
                        fail(f"{family}, {name}: {steps[-1]}; no tuple is in four blocks, and the number is {unions[i]}")
                amounts[f"{name}: solves paid"] += steps[-1].paid
                amounts[f"{name}: the number is known in the end"] += steps[-1].low == steps[-1].high
                amounts[f"{name}: the upper limit is the number in the end"] += steps[-1].high == unions[i]
            old = runs["r", False][i][1]
            for engine in "ag":
                with_zeros, without = runs[engine, True][i][1], runs[engine, False][i][1]
                name = f"{title}: {WAYS[engine]}"
                amounts[f"{name}, zeros: at some allowance behind CA31R without zeros"] += any(s.low < t.low or s.high > t.high for s, t in zip(with_zeros, old, strict=True))
                amounts[f"{name}, zeros: and in the end"] += with_zeros[-1].low < old[-1].low or with_zeros[-1].high > old[-1].high
                amounts[f"{name}, zeros: more solves than CA31R without zeros"] += with_zeros[-1].paid > old[-1].paid
                amounts[f"{name}, zeros: more solves, and the same limits"] += with_zeros[-1].paid > old[-1].paid and (with_zeros[-1].low, with_zeros[-1].high) == (old[-1].low, old[-1].high)
                amounts[f"{name}: more solves with zeros than without"] += with_zeros[-1].paid > without[-1].paid
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 6 blocks, after every number of solves",
            *(f"{name}: {amount}" for name, amount in amounts.items()), f"refused: {len(MALFORMED)} malformed requests"]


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


def path(size: int) -> Family:
    width, blocks = steps(size)
    return Family(width, tuple(blocks))


def two(size: int) -> Family:
    """The same, but one more name is shown, and is 0 in the even blocks and 1 in the odd ones. So there are two images."""
    return Family(9, tuple(Block(17, tuple(range(8, 17)), (Fixed(16, i % 2), *(Related(bool(i >> x & 1), x, x + 8) for x in range(8)))) for i in range(size)))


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


def sums(odd: bool, free: int) -> Family:
    """The two families of CA31D.Controls, with some more names that are shown and that nothing is said of"""
    width = 3 + free
    return Family(width, tuple(Block(width, tuple(range(width)), (says,)) for says in (Fixed(2, 1), Related(True, 2, 1), Related(True, 1, 0), Fixed(0, int(not odd)))))


def loads() -> Iterator[Load]:
    yield Load("20 rows and 20 columns", cells(20, 20), 4096 - 44 ** 2)
    yield Load("40 blocks in a ring", ring(40), 16 * 40)
    yield Load("40 blocks in a path", path(40), 16 * 41)
    yield Load("14 + 13 + 13 planes", space(14, 13, 13), 4096 - 2 * 3 * 3)
    yield Load("40 blocks with two images", two(40), 512)
    yield Load("10 blocks with one bit each", alone(10), 2 ** 10 - 1)
    yield Load("even sums", sums(False, 0), 7)
    yield Load("odd sums", sums(True, 0), 8)


def asked_of(item: Load) -> list[Asked]:
    """With as many solves as there are pairs, and with enough for all triples too. A look after as many solves as there are further blocks"""
    one = len(item.family.blocks) - 1
    return [Asked(engine, zeros, True, one, (allowed,)) for allowed in (comb(one + 1, 2), item.family.everything())
            for engine, zeros in (("r", False), ("r", True), ("g", False), ("a", True), ("g", True))]


def within(item: Load, asked: Asked, line: str) -> tuple[int, list[Seen]]:
    proved, steps = seen_after(line)
    if any(not s.low <= item.union <= s.high for s in steps):
        fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    return proved, steps


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The upper limit first, a look after as many solves as there are further blocks; zeros: all pairs are tested by position",
             "proved: pairs with a proof; paid: pairs and triples; numbered: those whose answer is looked at (none after the last look is); known after: solves after which the limits are those of the end;",
             "cells: looked up in the ledger; high: how often a high number of a triple is asked for; low: how often what is certain of one is; meet: steps along names in CA13H's store",
             "request | the number | way | allowed | proved | lower | upper | paid | numbered | known after | cells | high | low | meet"]
    for item in loads():
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(asked))
            proved, steps = within(item, asked, answer)
            end, ledger = steps[-1], program.functions(ticks, "CA30R.Ledger")
            numbered = program.functions(ticks, "CA27F.Union")["tuples"] - len(item.family.blocks)
            if numbered > end.paid or numbered < end.paid and end.left > 0:
                fail(f"{item.name}, {asked.title()}: the program says {answer}")
            each = replace(asked, parts=(1,) * end.paid)
            known = next(s.paid for s in seen_after(program.ask([item.family.text(each)], program.path.parent / "steps.tix")[0])[1] if (s.low, s.high) == (end.low, end.high))
            lines.append(" | ".join([item.name, str(item.union), asked.title(), *map(str, [proved, end.low, end.high, end.paid, numbered, known, ledger["look"],
                                     program.functions(ticks, "CA31D.Two")["possible"], ledger["certain"], program.functions(ticks, "CA13H.Store")["meet"]])]))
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
