#!/usr/bin/env python3
"""Step CA33E: limits for how much four blocks share, from their pairs and triples. The interval is compared with sets of tuples and
with an account that lists the rows of each block, and what the program does is counted and timed (doc/reports/REPORT-CA33E.md). Run by hand; the study's check covers agda/clients/CA33E and agda/test/refused/CA33E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33e/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33e/run.py record'         the same, but write agda/ca33e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33e/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca33e" / "recorded.txt"
MALFORMED: Final = ("i", "i 1 1", "i 1 1 1 1 1 1 1 0 0", "r 1 0 1 1 1 0 0", "r", "s 1 2 3", "s 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1", "q 1 0 4")

def fail(message: str) -> NoReturn:
    sys.exit(f"ca33e: {message}")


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
    for part in ("src", "clients", "ca33e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca33e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca33e" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Ends:
    """The limits in the end, the solves left, and the questions for all four that are left"""
    low: int
    high: int
    left: int
    spare: int

    @property
    def known(self) -> bool:
        return self.low == self.high


def ends_of(line: str) -> Ends:
    return Ends(*(int(n) for n in line.split()))


@dataclass(frozen=True)
class Numbers:
    """Of four sets: each one, each two, each three, in the order of the members. This is CA33E's formula for them, written anew with signs."""
    ones: tuple[int, ...]
    twos: tuple[int, ...]
    threes: tuple[int, ...]

    def limits(self) -> tuple[int, int]:
        """No region is negative. The number of tuples in just the members of I is a sum over the sets that hold I, with signs."""
        known = dict(zip(SETS, (*self.ones, *self.twos, *self.threes), strict=True))
        low, high = 0, min(self.threes)
        for inner in SETS:
            rest = sum((-1) ** (len(outer) - len(inner)) * n for outer, n in known.items() if inner <= outer)
            if len(inner) == 2:
                low = max(low, -rest)
            else:
                high = min(high, rest)
        return low, high

    def union(self, four: int) -> int:
        return sum(self.ones) - sum(self.twos) + sum(self.threes) - four

    def told(self) -> list[int]:
        low, high = self.limits()
        return [1, low, high, self.union(high), self.union(low)]

    def text(self) -> str:
        return " ".join(map(str, ["s", *self.ones, *self.twos, *self.threes]))


SETS: Final = tuple(frozenset(c) for size in (1, 2, 3) for c in combinations(range(4), size))
ALL: Final = frozenset(range(4))


def numbers_of(images: list[frozenset[Row]]) -> tuple[Numbers, int]:
    def shared(size: int) -> tuple[int, ...]:
        return tuple(len(frozenset.intersection(*c)) for c in combinations(images, size))
    return Numbers(shared(1), shared(2), shared(3)), shared(4)[0]


def sums(odd: bool, free: int) -> Family:
    """The two families of CA31D.Controls, with some more names that are shown and that nothing is said of"""
    width = 3 + free
    return Family(width, tuple(Block(width, tuple(range(width)), (says,)) for says in (Fixed(2, 1), Related(True, 2, 1), Related(True, 1, 0), Fixed(0, int(not odd)))))


def alone(free: int) -> Family:
    """Each of four blocks says that one bit is 1. Some more names are shown."""
    width = 4 + free
    return Family(width, tuple(Block(width, tuple(range(width)), (Fixed(i, 1),)) for i in range(4)))


GIVEN: Final = (0, 3, 6, 8, 10)


def of_sets(program: Program, every: Path) -> list[str]:
    """Each of the 15 sets of members has one tuple or none that shows just it."""
    found = list[tuple[Numbers, int]]()
    for chosen in product((0, 1), repeat=15):
        regions = dict(zip((*SETS, ALL), chosen, strict=True))
        counts = [sum(n for region, n in regions.items() if members <= region) for members in SETS]
        found.append((Numbers(tuple(counts[:4]), tuple(counts[4:10]), tuple(counts[10:])), regions[ALL]))
    amounts = Counter[str]()
    for (numbers, four), line in zip(found, program.ask([n.text() for n, _ in found], every), strict=True):
        low, high = numbers.limits()
        if [int(n) for n in line.split()] != numbers.told() or not low <= four <= high:
            fail(f"{numbers}, {four}: {line}")
        amounts["one number in the interval"] += low == high
        amounts["one number, and no triple is empty"] += low == high and min(numbers.threes) > 0
        amounts["one number, it is 0, and no triple is empty"] += low == high == 0 and min(numbers.threes) > 0
        amounts["one number, and it isn't 0"] += low == high > 0
        amounts[f"{high - low + 1} numbers in the interval"] += low < high
        for q in range(low, high + 1):
            # As many tuples for each region as the signs say. None is negative, so there are such sets.
            known = dict(zip((*SETS, ALL), (*numbers.ones, *numbers.twos, *numbers.threes, q), strict=True))
            if any(sum((-1) ** (len(outer) - len(inner)) * n for outer, n in known.items() if inner <= outer) < 0 for inner in known):
                fail(f"{numbers}: no sets with {q}")
    return [f"sets: all {len(found)} families of four sets with at most one tuple for each set of members", *(f"sets: {name}: {n}" for name, n in amounts.items() if n)]


def of_flats(names: int, families: Iterator[tuple[int, ...]]) -> list[str]:
    """Which numbers of an interval blocks have, if all names are shown. A block is a set of rows, as a number with a bit for each."""
    seen = dict[tuple[int, ...], set[int]]()
    total = zero = 0
    for a, b, c, e in families:
        total += 1
        ab, ac, ae, bc, be, ce = a & b, a & c, a & e, b & c, b & e, c & e
        threes = (ab & c, ab & e, ac & e, bc & e)
        if not all(threes):
            continue
        key = tuple(n.bit_count() for n in (a, b, c, e, ab, ac, ae, bc, be, ce, *threes))
        four = (ab & ce).bit_count()
        seen.setdefault(key, set()).add(four)
    wide = list[tuple[int, int]]()
    for key, fours in seen.items():
        low, high = Numbers(key[:4], key[4:10], key[10:]).limits()
        if not all(low <= n <= high for n in fours):
            fail(f"{key}: {fours}")
        zero += low == high == 0
        if low < high:
            wide.append((high - low + 1, len(fours)))
    return [f"blocks of {names} names, all shown: {total} families; numbers with no empty triple: {len(seen)}; of these with one number in the interval: {len(seen) - len(wide)}, and 0 is that number: {zero}",
            *(f"blocks of {names} names: {n} numbers in the interval, {k} of them found: {amount}" for (n, k), amount in sorted(Counter(wide).items()))]


def flats(names: int) -> list[int]:
    """All blocks that aren't empty: up to so many conditions as there are names"""
    rows = list(product((0, 1), repeat=names))
    conditions: list[Fixed | Related] = [Fixed(x, b) for x in range(names) for b in (0, 1)]
    conditions += [Related(d, x, y) for x, y in combinations(range(names), 2) for d in (False, True)]
    single = [sum(1 << i for i, row in enumerate(rows) if c.holds(row)) for c in conditions]
    found = {(1 << len(rows)) - 1}
    for _ in range(names):
        found |= {a & b for a in found for b in single}
    return sorted(found - {0})


def compared(program: Program) -> list[str]:
    every = program.path.parent / "all.tix"
    asked = list(small(random.Random(43)))
    amounts = Counter[str]()
    images = [[b.tuples() for b in f.blocks] for f in asked]
    unions = [len(frozenset[Row]().union(*sets)) for sets in images]
    counts = [numbers_of(sets) for sets in images]
    for numbers, four in counts:
        low, high = numbers.limits()
        amounts["blocks: one number in the interval"] += low == high
        amounts["blocks: no triple is empty"] += min(numbers.threes) > 0
        amounts["blocks: no triple is empty, one number in the interval"] += low == high and min(numbers.threes) > 0
        amounts["blocks: no triple is empty, and the only number is 0"] += low == high == 0 and min(numbers.threes) > 0
    for answers in range(11):
        for family, (numbers, four), line in zip(asked, counts, program.ask([f.text("r", answers) for f in asked], every), strict=True):
            tells, *rest = [int(n) for n in line.split()]
            if tells and [tells, *rest] != numbers.told() or not tells and not 1 <= rest[0] <= 10 - answers:
                fail(f"{family}, {answers} answers: {line}")
            amounts[f"read after {answers} answers: the limits are told"] += tells
    for given, more, spare in product(GIVEN, (0, 4, 10), (0, 1, 2)):
        old, new = (program.ask([f.text(engine, given, more, spare) for f in asked], every) for engine in "ei")
        where = f"{given} solves and {more} more, {'no question' if not spare else 'a question'} for all four"
        for family, (numbers, four), union, line, older in zip(asked, counts, unions, new, old, strict=True):
            e, o = ends_of(line), ends_of(older)
            low, high = numbers.limits()
            if not e.low <= union <= e.high or e.spare not in (spare, spare - 1) or spare and (e.left < o.left or e.spare < o.spare) or e.low < o.low or e.high > o.high:
                fail(f"{family}, {given}, {more}, {spare}: {e}, before {o}")
            if e.spare < spare and (low == high or not e.known) or more == 10 and (low == high or spare) and not e.known:
                fail(f"{family}, {given}, {more}, {spare}: {e}, the interval is {low} to {high}")
            if spare < 2:
                amounts[f"{where}: known, CA32P"] += o.known
                amounts[f"{where}: known, the interval"] += e.known
            if spare == 1:
                amounts[f"{where}: asked for all four, CA32P"] += spare - o.spare
                amounts[f"{where}: asked for all four, the interval"] += spare - e.spare
                amounts[f"{where}: solves saved"] += e.left - o.left
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    three, four_names = flats(3), flats(4)
    rng = random.Random(44)
    five = flats(5)
    return [*of_sets(program, every), f"compared: {len(asked)} families of four blocks", *(f"{name}: {amount}" for name, amount in amounts.items()),
            *of_flats(3, combinations(three, 4)), *of_flats(4, combinations(four_names, 4)), *of_flats(5, (tuple(rng.sample(five, 4)) for _ in range(500000))),
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int


def planes(free: int) -> Family:
    """The four planes of CA33E.Controls: all four share 1 of 8 points. Some more names are shown."""
    width = 3 + free
    says = (Related(False, 1, 0), Related(False, 2, 1), Fixed(1, 1), Fixed(2, 1))
    return Family(width, tuple(Block(width, tuple(range(width)), (c,)) for c in says))


def loads() -> Iterator[Load]:
    for free in (0, 9, 60):
        shown = f"{free} more bits"
        yield Load(f"four planes, {shown}", planes(free), 8 * 2 ** free)
        yield Load(f"even sums, {shown}", sums(False, free), 7 * 2 ** free)
        yield Load(f"odd sums, {shown}", sums(True, free), 8 * 2 ** free)
        yield Load(f"one of four bits, {shown}", alone(free), 15 * 2 ** free)


type Asked = tuple[str, int, int, int]


def asked_of(item: Load) -> list[Asked]:
    """Ten solves for the client, and one question for all four. The new way out also without it"""
    return [("e", 10, 0, 1), ("i", 10, 0, 1), ("i", 10, 0, 0), ("e", 0, 10, 1), ("i", 0, 10, 1)]


def title(asked: Asked) -> str:
    engine, given, _, spare = asked
    return f"{'CA32P' if engine == 'e' else 'the interval'}, {'the client first' if given else 'no client'}{'' if spare else ', no question for all four'}"


def within(item: Load, asked: Asked, line: str) -> Ends:
    end = ends_of(line)
    if not end.low <= item.union <= end.high or asked[-1] and not end.known:
        fail(f"{item.name}, {title(asked)}: {line}; the number is {item.union}")
    return end


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Ten solves for pairs and triples, for CA31R's client or all for the way out",
             "asked: questions for all four; blocks: how many were numbered, with the four single ones; cells: looked up in the ledger; meet: steps along names in CA13H's store",
             "request | the number | way | lower | upper | asked | blocks | cells | meet"]
    for item in loads():
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(*asked))
            end = within(item, asked, answer)
            lines.append(" | ".join(map(str, [item.name, item.union, title(asked), end.low, end.high, asked[3] - end.spare, program.functions(ticks, "CA27F.Union")["tuples"],
                                              program.functions(ticks, "CA30R.Ledger")["look"], program.functions(ticks, "CA13H.Store")["meet"]])))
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
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item in loads():
        for asked in asked_of(item):
            request = item.family.text(*asked)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            within(item, asked, answer)
            plan.append((item.name, title(asked), [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "requests", "elapsed ms", "allocated MB"])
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
