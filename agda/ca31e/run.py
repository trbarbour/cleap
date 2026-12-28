#!/usr/bin/env python3
"""Step CA31E: CA30R's solves given in parts. What is printed is compared with an account that lists the rows of each block, for
several divisions of the same number of solves, and what the program does is counted and timed (doc/reports/REPORT-CA31E.md). Run by
hand; the study's check covers agda/clients/CA31E and agda/test/refused/CA31E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31e/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31e/run.py record'         the same, but write agda/ca31e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31e/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca31e" / "recorded.txt"
MALFORMED: Final = ("r", "r 0", "r 0 2 1", "r 0 1 1 0 1", "r 0 1 1 1 1 1 0", "q 0 1 1 1 1 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31e: {message}")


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
    for part in ("src", "clients", "ca31e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca31e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca31e" / ".hpc")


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


PERIODS: Final = (0, 1, 3)


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(29)))
    rng = random.Random(31)
    every = program.path.parent / "all.tix"
    unions = [len(frozenset[Row]().union(*(b.tuples() for b in f.blocks))) for f in asked]
    ones = [(1,) * f.everything() for f in asked]
    amounts = Counter[str]()

    def printed(engine: str, period: int, parts: list[tuple[int, ...]]) -> list[str]:
        return program.ask([f.text(engine, period, p) for f, p in zip(asked, parts, strict=True)], every)

    # Everything a client keeps, after some of the solves or all, for five divisions
    for period in PERIODS:
        totals = [rng.choice((rng.randint(0, f.everything()), rng.randint(0, 8), f.everything())) for f in asked]
        whole = printed("s", period, [(t,) for t in totals])
        divisions: list[list[tuple[int, ...]]] = [[(1,) * t for t in totals], [(0,) * 3 + (t, 0) for t in totals], *([divided(rng, t) for t in totals] for _ in range(3))]
        for parts in divisions:
            if printed("s", period, parts) != whole:
                fail(f"checkpoints {period}: another division gives another client")
        if printed("o", period, [(t,) for t in totals]) != whole:
            fail(f"checkpoints {period}: with CA30R's test the client is another one")
        for family, union, total, line in zip(asked, unions, totals, whole, strict=True):
            client = kept(line, len(family.blocks))
            if account_of(family, client) != total - client.left or not client.low <= union <= client.high or client.waiting and client.left:
                fail(f"{family.text('s', period, (total,))}: {client}")
        amounts["clients compared, with six divisions each"] += len(asked)

    runs = {period: [seen_after(line) for line in printed("r", period, ones)] for period in PERIODS}
    moment = [seen_after(line) for line in printed("n", 0, ones)]
    again = [seen_after(line) for line in printed("f", 0, ones)]

    def falls(steps: list[Seen]) -> bool:
        return any(x.low > y.low or x.high < y.high for x, y in zip(steps, steps[1:]))

    for i, (family, union) in enumerate(zip(asked, unions, strict=True)):
        for period in PERIODS:
            steps = runs[period][i]
            if len(steps) != family.everything() + 1 or falls(steps) or any(not s.low <= union <= s.high or s.paid + s.left != k for k, s in enumerate(steps)):
                fail(f"{family}, checkpoints {period}: {steps}")
        if any((a.paid, a.left) != (b.paid, b.left) or a.left and a != b for a, b in zip(runs[0][i], again[i], strict=True)):
            fail(f"{family}: {runs[0][i]}, and CA30R from the start again {again[i]}")
        rounds, each_one, third = (runs[p][i][-1] for p in PERIODS)
        amounts["families, one solve after the other"] += 1
        amounts["  the limits of CA30R from the start again get wider at some point"] += falls(again[i])
        amounts["  the limits for the moment get wider at some point"] += falls(moment[i])
        amounts["  with a look after each solve, fewer are paid in the end"] += each_one.paid < rounds.paid
        amounts["  the same with a look after three"] += third.paid < rounds.paid
        amounts["  with a look after each solve, more are paid in the end"] += each_one.paid > rounds.paid
        amounts["  solves paid with looks between the rounds only"] += rounds.paid
        amounts["  after each three solves"] += third.paid
        amounts["  after each solve"] += each_one.paid
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 6 blocks, with checkpoints between the rounds, and also after each solve or each three",
            *(f"{name}: {amount}" for name, amount in amounts.items()),
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int

    def parts(self) -> tuple[int, ...]:
        """One solve for each further block, as often as all pairs need. For the blocks with one bit each: all triples too"""
        size = len(self.family.blocks)
        pairs, one = comb(size, 2), size - 1
        return (one,) * (self.family.everything() // one if "bit" in self.name else pairs // one)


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


def loads() -> Iterator[Load]:
    for size in (20, 40):
        yield Load(f"{size} blocks in a path", path(size), 16 * (size + 1))
        yield Load(f"{size} blocks, the last holds the others", hub(size), 2 ** (size + 4))
        yield Load(f"{size} blocks with two images", two(size), 512)
    yield Load("10 blocks with one bit each", alone(10), 2 ** 10 - 1)


type Asked = tuple[str, int, tuple[int, ...]]


def asked_of(item: Load) -> list[Asked]:
    """In parts, with four kinds of checkpoints; the same solves at once; CA30R from the start again after each part, and once"""
    parts = item.parts()
    total = (sum(parts),)
    return [*(("r", period, parts) for period in (0, 1, 10, parts[0])), ("r", 0, total), ("f", 0, parts), ("b", 0, total)]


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
    lines = ["what one request does. Engines: r the client, f CA30R from the start again after each part, b CA30R once. The number says after how many",
             "solves there is a checkpoint inside a round, with 0 none. single: blocks numbered alone; solved: pairs and triples; limits: how often both",
             "limits are computed; meet: steps along names in CA13H's store",
             "request | the number | engine | parts | lower | upper | left | single | solved | limits | meet"]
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
            lines.append(" | ".join([item.name, str(item.union), title(asked), *map(str, [end.low, end.high, end.left, single, solved, program.functions(ticks, "CA30R.Ledger")["limits"],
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
