#!/usr/bin/env python3
"""Step CA31R: solves given in parts, with CA31D's limits. What is printed is compared with an account that lists the rows of each
block, for several divisions of the same number of solves, and what the program does is counted and timed (doc/reports/REPORT-CA31R.md). Run by
hand; the study's check covers agda/clients/CA31R and agda/test/refused/CA31R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31r/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31r/run.py record'         the same, but write agda/ca31r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31r/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from itertools import product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca31r" / "recorded.txt"
MALFORMED: Final = ("r", "r 0", "r 0 2 1", "r 0 1 1 0 1", "r 0 1 1 1 1 1 0", "q 0 1 1 1 1 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31r: {message}")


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

    def text(self, engine: str, period: int, parts: tuple[int, ...]) -> str:
        return " ".join([engine, *map(str, [period, len(parts), *parts, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())])])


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
    for part in ("src", "clients", "ca31r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca31r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca31r" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int


def seen_after(line: str) -> list[Seen]:
    numbers = [int(n) for n in line.split()]
    return [Seen(*numbers[i:i + 4]) for i in range(0, len(numbers), 4)]


@dataclass(frozen=True)
class Kept:
    """The whole client, as engine `s` prints it. A cell: low, high, and the third members with their numbers"""
    waiting: bool
    left: int
    low: int
    high: int
    questions: tuple[tuple[int, ...], ...]
    cells: dict[tuple[int, int], tuple[int, int, dict[int, int]]]


def kept(line: str, size: int) -> Kept:
    numbers = iter(int(n) for n in line.split())
    waiting, left, low, high = (next(numbers) for _ in range(4))
    questions: list[tuple[int, ...]] = []
    if waiting:
        next(numbers)
        for _ in range(next(numbers)):
            questions.append(tuple(next(numbers) for _ in range(next(numbers))))
        for _ in range(next(numbers)):
            next(numbers)
    cells = {(a, b): (next(numbers), next(numbers), {next(numbers): next(numbers) for _ in range(next(numbers))}) for a in range(size) for b in range(size)}
    if next(numbers, None) is not None:
        fail(f"there is more than a client: {line}")
    return Kept(bool(waiting), left, low, high, tuple(questions), cells)


def account_of(family: Family, client: Kept) -> int:
    """How many solves the ledger shows, each of them checked with sets. A block's name is counted from the newest one."""
    images = [b.tuples() for b in reversed(family.blocks)]
    names = range(len(images))
    solved = 0
    for a, b in product(names, repeat=2):
        low, high, thirds = client.cells[a, b]
        shared, most = len(images[a] & images[b]), min(len(images[a]), len(images[b]))
        if (low, high) not in {(shared, shared), (0, most)} or any(v != len(images[a] & images[b] & images[c]) for c, v in thirds.items()):
            fail(f"{family}: the cell of {a} and {b} is {client.cells[a, b]}")
        # A pair that would be free has a high number of 0, and then nobody pays for it.
        solved += (a < b and low == high and most > 0) + len(thirds)
    return solved


def divided(rng: random.Random, total: int) -> tuple[int, ...]:
    """Up to 6 parts, some of them 0"""
    cuts = sorted(rng.randint(0, total) for _ in range(rng.randrange(6)))
    return tuple(b - a for a, b in zip([0, *cuts], [*cuts, total], strict=True))


def compositions(total: int) -> Iterator[tuple[int, ...]]:
    """All divisions into parts that aren't 0, in every order"""
    if total == 0:
        yield ()
    for first in range(1, total + 1):
        for rest in compositions(total - first):
            yield first, *rest


def sums(odd: bool) -> Family:
    """The two families of CA31D.Controls that have the same number for each block, pair and triple"""
    return Family(3, tuple(Block(3, (0, 1, 2), (says,)) for says in (Fixed(2, 1), Related(True, 2, 1), Related(True, 1, 0), Fixed(0, int(not odd)))))


PERIODS: Final = (0, 1, 3)
SMALLER: Final = {"r": "CA30R's three rounds first", "u": "a round for the upper limit before CA30R's triples"}
WHOLE: Final = {"r": "s", "u": "t"}


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(31)))
    rng = random.Random(33)
    every = program.path.parent / "all.tix"
    unions = [len(frozenset[Row]().union(*(b.tuples() for b in f.blocks))) for f in asked]
    ones = [(1,) * f.everything() for f in asked]
    amounts = Counter[str]()

    def printed(engine: str, period: int, parts: list[tuple[int, ...]]) -> list[str]:
        return program.ask([f.text(engine, period, p) for f, p in zip(asked, parts, strict=True)], every)

    # Everything a client keeps, after some of the solves or all, for six divisions
    for engine, period in product("ru", PERIODS):
        totals = [rng.choice((rng.randint(0, f.everything()), rng.randint(0, 8), f.everything())) for f in asked]
        whole = printed(WHOLE[engine], period, [(t,) for t in totals])
        divisions: list[list[tuple[int, ...]]] = [[(1,) * t for t in totals], [(0,) * 3 + (t, 0) for t in totals], *([divided(rng, t) for t in totals] for _ in range(3))]
        for parts in divisions:
            if printed(WHOLE[engine], period, parts) != whole:
                fail(f"{engine}, checkpoints {period}: another division gives another client")
        for family, union, total, line in zip(asked, unions, totals, whole, strict=True):
            client = kept(line, len(family.blocks))
            if account_of(family, client) != total - client.left or not client.low <= union <= client.high or client.waiting and client.left:
                fail(f"{family.text(WHOLE[engine], period, (total,))}: {client}")
        amounts["clients compared, with six divisions each"] += len(asked)

    def every_step(engine: str, period: int) -> list[list[Seen]]:
        return [seen_after(line) for line in printed(engine, period, ones)]

    def falls(steps: list[Seen]) -> bool:
        return any(x.low > y.low or x.high < y.high for x, y in zip(steps, steps[1:]))

    def inside(steps: list[Seen], others: list[Seen]) -> bool:
        return all(b.low <= a.low and a.high <= b.high for a, b in zip(steps, others, strict=True))

    again, moment = every_step("f", 0), every_step("n", 0)
    old = {period: every_step("e", period) for period in PERIODS}
    for i, family in enumerate(asked):
        amounts["families, one solve after the other"] += 1
        amounts["  CA31D from the start again: the limits get wider at some point"] += falls(again[i])
        amounts["  CA31D from the start again: the upper limit gets larger at some point"] += any(x.high < y.high for x, y in zip(again[i], again[i][1:]))
        amounts["  the limits for the moment get wider at some point"] += falls(moment[i])
    for engine, period in product("ru", PERIODS):
        runs = every_step(engine, period)
        where = f"{SMALLER[engine]}, " + ("looks between the rounds" if period == 0 else f"and a look after each {period}")
        for family, union, steps, fresh, before in zip(asked, unions, runs, again, old[period], strict=True):
            if len(steps) != family.everything() + 1 or falls(steps) or any(not s.low <= union <= s.high or s.paid + s.left != k for k, s in enumerate(steps)):
                fail(f"{family}, {engine}, checkpoints {period}: {steps}")
            if engine == "r" and not inside(steps, before):
                fail(f"{family}, checkpoints {period}: {steps}, and CA31E's client {before}")
            end = steps[-1]
            if not inside([end], [fresh[-1]]):
                fail(f"{family}, {engine}, checkpoints {period}: at the end {end}, and CA31D {fresh[-1]}")
            amounts[f"{where}: solves paid"] += end.paid
            amounts[f"{where}: the number is known in the end"] += end.low == end.high
            amounts[f"{where}: CA31E's client knows it in the end"] += before[-1].low == before[-1].high
            amounts[f"{where}: at some point the limits are not within CA31E's"] += not inside(steps, before)
            amounts[f"{where}: at some point they are not within CA31D's from the start"] += not inside(steps, fresh)
            amounts[f"{where}: in the end they are smaller than CA31D's"] += (end.low, end.high) != (fresh[-1].low, fresh[-1].high)
    splits = [parts for total in range(12) for parts in compositions(total)]
    for engine, period in product("ru", PERIODS):
        ends = [[seen_after(line)[-1] for line in program.ask([sums(odd).text(engine, period, parts) for parts in splits], every)] for odd in (False, True)]
        by_total = {sum(parts): end for parts, end in zip(splits, ends[0], strict=True)}
        if ends[0] != ends[1] or any(by_total[sum(parts)] != end for parts, end in zip(splits, ends[0], strict=True)):
            fail(f"{engine}, checkpoints {period}: the two families with 7 and 8 tuples are told apart, or a division matters")
        if any(not (end.low <= 7 and 8 <= end.high) for end in ends[0]) or (by_total[11].low, by_total[11].high, by_total[11].paid) != (7, 8, 10):
            fail(f"{engine}, checkpoints {period}: {by_total}")
        amounts["divisions of 0 to 11 solves for the two families with 7 and 8 tuples, always the same limits for both"] += len(splits)
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 6 blocks",
            *(f"{name}: {amount}" for name, amount in amounts.items()), f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int

    def few(self) -> bool:
        return len(self.family.blocks) <= 10

    def parts(self) -> tuple[int, ...]:
        """One solve for each further block, as often as all pairs need. For ten blocks or fewer: all triples too"""
        one = len(self.family.blocks) - 1
        total = self.family.everything() if self.few() else comb(one + 1, 2)
        return (one,) * -(-total // one)


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def path(size: int) -> Family:
    width, blocks = steps(size)
    return Family(width, tuple(blocks))


def hub(size: int) -> Family:
    """Blocks that show one count each, and have nothing in common. The last block shows everything."""
    width = size + 4
    return Family(width, (*(Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size))) for i in range(size - 1)), Block(width, tuple(range(width)), ())))


def same(size: int) -> Family:
    """8 names are shown and 8 hidden. Each block ties its hidden names to the shown ones in its own way, and the images are the same."""
    return Family(8, tuple(Block(16, tuple(range(8, 16)), tuple(Related(bool(i >> x & 1), x, x + 8) for x in range(8))) for i in range(size)))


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


def cells(size: int, rows: int) -> Family:
    """A table of 64 by 64. Some blocks show a row each, and then the others a column each."""
    def fixed(start: int, number: int) -> Block:
        return Block(12, tuple(range(12)), tuple(Fixed(start + k, number >> k & 1) for k in range(6)))
    return Family(12, (*(fixed(6, i) for i in range(rows)), *(fixed(0, i) for i in range(size - rows))))


def loads() -> Iterator[Load]:
    yield Load("40 blocks in a path", path(40), 16 * 41)
    yield Load("40 blocks in a ring", ring(40), 16 * 40)
    yield Load("2 rows and 38 columns", cells(40, 2), 128 + 62 * 38)
    yield Load("20 rows and 20 columns", cells(40, 20), 4096 - 44 ** 2)
    yield Load("40 blocks, the last holds the others", hub(40), 2 ** 44)
    yield Load("40 blocks with two images", two(40), 512)
    yield Load("10 blocks with one bit each", alone(10), 2 ** 10 - 1)
    yield Load("4 blocks, even sums", sums(False), 7)
    yield Load("4 blocks, odd sums", sums(True), 8)


type Asked = tuple[str, int, tuple[int, ...]]


def asked_of(item: Load) -> list[Asked]:
    """In parts, with looks between the rounds and also after each part's number of solves; CA31E's client with the same looks; CA31D
    from the start again after each part, and once. With few blocks also a look after each solve, and the round for the upper limit first"""
    parts = item.parts()
    one, total = parts[0], (sum(parts),)
    more: list[Asked] = [("r", 1, parts), ("u", one, parts), ("u", 1, parts)] if item.few() else []
    return [("r", 0, parts), ("r", one, parts), *more, ("e", one, parts), ("f", 0, parts), ("b", 0, total)]


def title(asked: Asked) -> str:
    engine, period, parts = asked
    given = f"{len(parts)} x {parts[0]}" if len(parts) > 1 else str(parts[0])
    return f"{engine} {period} | {given}"


def within(item: Load, asked: Asked, line: str) -> Seen:
    steps = seen_after(line)
    if any(not s.low <= item.union <= s.high for s in steps):
        fail(f"{item.name}, {title(asked)}: {line}; the number is {item.union}")
    return steps[-1]


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Engines: r the client, u with a round for the upper limit before CA30R's triples, e CA31E's client, f CA31D from the",
             "start again after each part, b CA31D once. The number says after how many solves there is a checkpoint inside a round, with 0 none",
             "single: blocks numbered alone; solved: pairs and triples; known after: solves after which the limits are those of the end; limits: how often",
             "CA30R's or CA31D's are computed; meet: steps along names in CA13H's store",
             "request | the number | engine | parts | lower | upper | left | single | solved | known after | limits | meet"]
    for item in loads():
        for asked in asked_of(item):
            engine, period, parts = asked
            answer, ticks = program.work(item.family.text(engine, period, parts))
            end = within(item, asked, answer)
            size, tuples = len(item.family.blocks), program.functions(ticks, "CA27F.Union")["tuples"]
            single = size * (len(parts) + 1 if engine == "f" else 1)
            solved = sum(s.paid for s in seen_after(answer)) if engine == "f" else end.paid
            if single + solved != tuples:
                fail(f"{item.name}, {title(asked)}: {tuples} blocks are numbered, and the program says {answer}")
            looks = program.functions(ticks, "CA30R.Ledger")["limits"] + program.functions(ticks, "CA31D.Two")["two'45'limits"]
            reached = next(s.paid for s in seen_after(program.ask([item.family.text(engine, period, (1,) * sum(parts))], program.path.parent / "steps.tix")[0])
                           if (s.low, s.high) == (end.low, end.high)) if engine in "rue" else 0
            lines.append(" | ".join([item.name, str(item.union), title(asked), *map(str, [end.low, end.high, end.left, single, solved, reached or "-", looks,
                                     program.functions(ticks, "CA13H.Store")["meet"]])]))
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
    print("request | engine | parts | requests | elapsed ms: median (range) | allocated MB | live MB")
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
