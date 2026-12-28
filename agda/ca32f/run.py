#!/usr/bin/env python3
"""Step CA32F: solves given in parts, with a sweep after each solved pair. Ledgers and limits are compared with an account that lists the
rows of each block, for several divisions of the same number of solves, and what the program does is counted and timed
(doc/reports/REPORT-CA32F.md). Run by hand; the study's check covers agda/clients/CA32F and agda/test/refused/CA32F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32f/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32f/run.py record'         the same, but write agda/ca32f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32f/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca32f" / "recorded.txt"
MALFORMED: Final = ("r", "r 1 0", "r 1 0 2 1", "r 1 0 1 1 0 1", "r 1 0 1 1 1 1 1 0", "q 1 0 1 1 1 1 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32f: {message}")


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

    def text(self, engine: str, rule: int, period: int, parts: tuple[int, ...]) -> str:
        return " ".join([engine, *map(str, [rule, period, len(parts), *parts, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())])])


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
    for part in ("src", "clients", "ca32f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca32f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca32f" / ".hpc")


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
    """How many solves the ledger can show at most, each cell checked with sets. A block's name is counted from the newest one."""
    images = [b.tuples() for b in reversed(family.blocks)]
    names = range(len(images))
    known = 0
    for a, b in product(names, repeat=2):
        low, high, thirds = client.cells[a, b]
        if not low <= len(images[a] & images[b]) <= high or any(v != len(images[a] & images[b] & images[c]) for c, v in thirds.items()):
            fail(f"{family}: the cell of {a} and {b} is {client.cells[a, b]}")
        known += (a < b and low == high) + len(thirds)
    return known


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


PERIODS: Final = (0, 1, 3)
RULES: Final = {0: "no sweep", 1: "near sweep", 5: "sweep over all pairs"}
WHOLE: Final = {"r": "s", "u": "t"}


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(31)))
    rng = random.Random(37)
    every = program.path.parent / "all.tix"
    unions = [len(frozenset[Row]().union(*(b.tuples() for b in f.blocks))) for f in asked]
    ones = [(1,) * f.everything() for f in asked]
    amounts = Counter[str]()

    def printed(engine: str, rule: int, period: int, parts: list[tuple[int, ...]]) -> list[str]:
        return program.ask([f.text(engine, rule, period, p) for f, p in zip(asked, parts, strict=True)], every)

    # Everything a client keeps, after some of the solves or all, for four divisions
    for engine, (rule, period) in product("ru", ((1, 0), (1, 1), (1, 3), (5, 0))):
        totals = [rng.choice((rng.randint(0, f.everything()), rng.randint(0, 8), f.everything())) for f in asked]
        whole = printed(WHOLE[engine], rule, period, [(t,) for t in totals])
        divisions: list[list[tuple[int, ...]]] = [[(1,) * t for t in totals], [(0,) * 3 + (t, 0) for t in totals], [divided(rng, t) for t in totals]]
        for parts in divisions:
            if printed(WHOLE[engine], rule, period, parts) != whole:
                fail(f"{engine}, {RULES[rule]}, checkpoints {period}: another division gives another client")
        for family, union, total, line in zip(asked, unions, totals, whole, strict=True):
            client = kept(line, len(family.blocks))
            if account_of(family, client) < total - client.left or not client.low <= union <= client.high or client.waiting and client.left:
                fail(f"{family.text(WHOLE[engine], rule, period, (total,))}: {client}")
        amounts["clients compared, with four divisions each"] += len(asked)

    # The limits after each solve
    for engine, period in product("ru", PERIODS):
        runs = {rule: [seen_after(line) for line in printed(engine, rule, period, ones)] for rule in RULES}
        where = ("CA30R's rounds first, " if engine == "r" else "the round for the upper limit early, ") + ("looks between the rounds" if period == 0 else f"a look after each {period}")
        for rule, name in RULES.items():
            for family, union, steps, plain in zip(asked, unions, runs[rule], runs[0], strict=True):
                if (len(steps) != family.everything() + 1 or any(not s.low <= union <= s.high or s.paid + s.left != k for k, s in enumerate(steps))
                        or any(x.low > y.low or x.high < y.high for x, y in zip(steps, steps[1:]))):
                    fail(f"{family}, {engine}, {name}, checkpoints {period}: {steps}")
                end, before = steps[-1], plain[-1]
                amounts[f"{where}, {name}: solves paid"] += end.paid
                amounts[f"{where}, {name}: the number is known in the end"] += end.low == end.high
                if rule:
                    amounts[f"{where}, {name}: fewer solves than without"] += end.paid < before.paid
                    amounts[f"{where}, {name}: more solves than without"] += end.paid > before.paid
                    amounts[f"{where}, {name}: the last limits are wider than without"] += end.low < before.low or end.high > before.high
                    amounts[f"{where}, {name}: at some point the limits are wider than without"] += any(a.low < b.low or a.high > b.high for a, b in zip(steps, plain, strict=True))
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

    def parts(self) -> tuple[int, ...]:
        """One solve for each further block, as often as all pairs need"""
        one = len(self.family.blocks) - 1
        return (one,) * -(-comb(one + 1, 2) // one)


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def path(size: int) -> Family:
    width, blocks = steps(size)
    return Family(width, tuple(blocks))


def chain(size: int) -> Family:
    """Each block says one thing less than the one before, so its image is twice as large and holds that one."""
    width = size + 4
    return Family(width, tuple(Block(width, tuple(range(width)), tuple(Fixed(4 + k, 1) for k in range(i, size))) for i in range(size)))


def chains(size: int) -> Family:
    """Two such chains, taken in turn. The last name tells them apart, so they share nothing."""
    half, width = size // 2, size // 2 + 5
    return Family(width, tuple(Block(width, tuple(range(width)), (Fixed(width - 1, which), *(Fixed(4 + k, 1) for k in range(i, half)))) for i in range(half) for which in (0, 1)))


def images(size: int, bits: int, names: int) -> Family:
    """`names` names are shown and as many hidden. Each block ties its hidden names to the shown ones in its own way. The last `bits` shown names
    are fixed to a number, in turn. So there are that many different images of one size, and they share nothing."""
    tied = tuple(range(names, 2 * names + bits))
    return Family(names + bits, tuple(Block(2 * names + bits, tied, (*(Fixed(2 * names + b, i >> b & 1) for b in range(bits)), *(Related(bool(i >> (x % 8) & 1), x, x + names) for x in range(names))))
                                      for i in range(size)))


def loads() -> Iterator[Load]:
    yield Load("40 blocks in a path", path(40), 16 * 41)
    yield Load("40 blocks in a chain", chain(40), 2 ** 43)
    yield Load("40 blocks in two chains", chains(40), 2 ** 24)
    yield Load("40 blocks with two images", images(40, 1, 8), 2 ** 9)
    yield Load("40 blocks with two images, 24 names each", images(40, 1, 24), 2 ** 25)
    yield Load("40 blocks with eight images", images(40, 3, 8), 2 ** 11)


type Asked = tuple[str, int, int, tuple[int, ...]]


def asked_of(item: Load) -> list[Asked]:
    """Without and with the near sweep, with looks between the rounds and also after each part's number of solves"""
    parts = item.parts()
    return [("r", rule, period, parts) for period in (0, parts[0]) for rule in (0, 1)]


def title(asked: Asked) -> str:
    _, rule, period, parts = asked
    return f"{RULES[rule]}, {period} | {len(parts)} x {parts[0]}"


def within(item: Load, asked: Asked, line: str) -> Seen:
    steps = seen_after(line)
    if any(not s.low <= item.union <= s.high for s in steps):
        fail(f"{item.name}, {title(asked)}: {line}; the number is {item.union}")
    return steps[-1]


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The number after the rule says after how many solves there is a checkpoint inside a round, with 0 none",
             "solved: pairs and triples; known after: solves after which the limits are those of the end; looks: how often the limits are computed;",
             "tried: ordered pairs that a sweep looks at; passed on: those that told something; meet: steps along names in CA13H's store",
             "request | the number | rule, checkpoints | parts | lower | upper | left | solved | known after | looks | tried | passed on | meet"]
    for item in loads():
        for asked in asked_of(item):
            engine, rule, period, parts = asked
            answer, ticks = program.work(item.family.text(engine, rule, period, parts))
            end = within(item, asked, answer)
            if len(item.family.blocks) + end.paid != program.functions(ticks, "CA27F.Union")["tuples"]:
                fail(f"{item.name}, {title(asked)}: the program says {answer}")
            known = next(s.paid for s in seen_after(program.ask([item.family.text(engine, rule, period, (1,) * sum(parts))], program.path.parent / "steps.tix")[0])
                         if (s.low, s.high) == (end.low, end.high))
            sweeps = program.functions(ticks, "CA31F.Sweep")
            lines.append(" | ".join([item.name, str(item.union), title(asked), *map(str, [end.low, end.high, end.left, end.paid, known,
                                     program.functions(ticks, "CA31D.Two")["two'45'limits"], sweeps["try"], sweeps["passed'45'on"], program.functions(ticks, "CA13H.Store")["meet"]])]))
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
    print("request | rule, checkpoints | parts | requests | elapsed ms: median (range) | allocated MB | live MB")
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
