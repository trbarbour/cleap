#!/usr/bin/env python3
"""Step CA31P: CA30R with a first round that the caller chooses. What is printed is compared with an account that lists the rows of
each block, for every allowance and for hints of all kinds, and what the program does is counted and timed
(doc/reports/REPORT-CA31P.md). Run by hand; the study's check covers agda/clients/CA31P and agda/test/refused/CA31P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31p/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31p/run.py record'         the same, but write agda/ca31p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31p/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca31p" / "recorded.txt"
# The last three: half a pair, a block that isn't there, and an unknown letter
MALFORMED: Final = ("s", "s 1", "s 1 0 0 1", "s 1 0 0 1 1", "h 1 1 0 0 1 1 0", "h 1 2 0 1 0 1 1 0", "q 1 0 0 1 1 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31p: {message}")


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

    def text(self, engine: str, allowed: int, names: tuple[int, ...]) -> str:
        """The names are places in `blocks`. The program counts from the newest block."""
        last = len(self.blocks) - 1
        return " ".join([engine, *map(str, [allowed, len(names), *(last - x for x in names), self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())])])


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
    for part in ("src", "clients", "ca31p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca31p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca31p" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

type Printed = tuple[int, int, int]


def three(line: str) -> Printed:
    """The lower limit, the upper one, and how many were solved"""
    low, high, used = (int(n) for n in line.split())
    return low, high, used


def cells_right(family: Family, line: str) -> None:
    """Each pair's low and high number is checked with sets: both are the true one, or nothing is claimed."""
    images = [b.tuples() for b in reversed(family.blocks)]
    numbers = iter(int(n) for n in line.split())
    for a, b in product(range(len(images)), repeat=2):
        cell = (next(numbers), next(numbers))
        if cell not in {(len(images[a] & images[b]),) * 2, (0, min(len(images[a]), len(images[b])))}:
            fail(f"{family}: the cell of {a} and {b} is {cell}")


def some_hints(rng: random.Random, size: int) -> list[tuple[int, int]]:
    """Any pairs: some twice, some reversed, some of a block with itself"""
    hints = [(rng.randrange(size), rng.randrange(size)) for _ in range(rng.randrange(2 * size))] if size else []
    return [h for pair in hints for h in rng.choice(([pair], [pair], [pair, pair], [pair, pair[::-1]]))]


def cleaned(hints: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Each pair once, where it came first, and none of a block with itself"""
    seen = set[frozenset[int]]()
    kept = []
    for a, b in hints:
        if a != b and frozenset((a, b)) not in seen:
            seen.add(frozenset((a, b)))
            kept.append((a, b))
    return kept


def flat(hints: list[tuple[int, int]]) -> tuple[int, ...]:
    return tuple(x for pair in hints for x in pair)


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(29)))
    rng = random.Random(37)
    every = program.path.parent / "all.tix"
    amounts = Counter[str]()
    given = [some_hints(rng, len(f.blocks)) for f in asked]
    # Every allowance, for no more than 12 solves, and then enough for everything
    runs = [(f, h, k) for f, h in zip(asked, given, strict=True) for k in sorted({*range(min(f.everything(), 12) + 1), f.everything()})]

    def printed(engine: str, names: list[tuple[int, ...]]) -> list[str]:
        return program.ask([f.text(engine, k, ns) for (f, _, k), ns in zip(runs, names, strict=True)], every)

    hinted = printed("h", [flat(h) for _, h, _ in runs])
    if hinted != printed("h", [flat(cleaned(h)) for _, h, _ in runs]):
        fail("a hint that comes again, or a block with itself, changes something")
    plain = printed("s", [() for _ in runs])
    unions = {f: len(frozenset[Row]().union(*(b.tuples() for b in f.blocks))) for f in asked}
    for (family, hints, allowed), line, own in zip(runs, hinted, plain, strict=True):
        (low, high, used), (low_own, high_own, _) = three(line), three(own)
        if not low <= unions[family] <= high or used > allowed:
            fail(f"{family}, {hints}, {allowed}: {line}; the number is {unions[family]}")
        amounts["allowances"] += 1
        amounts["  the hints give closer limits than CA30R's first round"] += high - low < high_own - low_own
        amounts["  they give wider ones"] += high - low > high_own - low_own
    for (family, _, _), line in zip(runs, printed("k", [flat(h) for _, h, _ in runs]), strict=True):
        cells_right(family, line)
    amounts["hints given"] = sum(map(len, given))
    amounts["  of these twice, reversed or a block with itself"] = sum(len(h) - len(cleaned(h)) for h in given)
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 6 blocks, each with random hints: the number is always between the limits, each pair's cell has the true number or claims nothing,",
            "and hints that come again, reversed or with one block change neither the limits nor the solves",
            *(f"{name}: {amount}" for name, amount in amounts.items()),
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows. The orders are the caller's: names of blocks."""
    name: str
    family: Family
    union: int
    orders: tuple[tuple[str, tuple[int, ...]], ...]


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def path(size: int) -> Family:
    width, blocks = steps(size)
    return Family(width, tuple(blocks))


def apart(size: int) -> Family:
    """The oldest 6 names are a number of its own for each block, and 4 newer ones are free. So the images have 16 tuples each and share nothing."""
    return Family(10, tuple(Block(10, tuple(range(10)), tuple(Fixed(4 + b, i >> b & 1) for b in range(6))) for i in range(size)))


def changed(family: Family, places: list[int]) -> Family:
    return Family(family.positions, tuple(family.blocks[x] for x in places))


def loads() -> Iterator[Load]:
    rng = random.Random(41)
    for size in (20, 40):
        mixed = rng.sample(range(size), size)
        places = rng.sample(range(size), size)
        along = tuple(places.index(x) for x in range(size))
        yield Load(f"{size} blocks in a path, in order", path(size), 16 * (size + 1), (("along the path", tuple(range(size))), ("shuffled", tuple(mixed))))
        yield Load(f"{size} blocks in a path, changed round", changed(path(size), places), 16 * (size + 1), (("along the path", along), ("as they stand", tuple(range(size))), ("shuffled", tuple(mixed))))
        yield Load(f"{size} blocks apart", apart(size), 16 * size, (("as they stand", tuple(range(size))), ("shuffled", tuple(mixed))))


@dataclass(frozen=True)
class Asked:
    engine: str
    order: str
    allowed: int
    names: tuple[int, ...]

    def title(self) -> str:
        return f"{self.order} | {self.allowed}"


def asked_of(item: Load) -> list[Asked]:
    """Each order with matched allowances: one, two and four solves for each further block, and all pairs"""
    size = len(item.family.blocks)
    return [Asked(engine, order, allowed, names) for allowed in (0, size - 1, 2 * (size - 1), 4 * (size - 1), comb(size, 2))
            for engine, order, names in [("s", "CA30R's star", ()), *(("o", order, names) for order, names in item.orders)]]


def plans_of(item: Load) -> list[Asked]:
    """The request is read and the hints are made, and nothing is solved. Without an order: only read"""
    return [Asked("p", "hints only: none", 0, ()), Asked("p", "hints only: along", 0, item.orders[0][1])]


def within(item: Load, asked: Asked, line: str) -> Printed:
    low, high, used = three(line)
    if not low <= item.union <= high or used > asked.allowed:
        fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    return low, high, used


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The order gives the hints: its neighbours. CA30R's star is the run without hints",
             "solved: pairs and triples, without the single blocks; meet: steps along names in CA13H's store",
             "request | the number | order | allowed | lower | upper | solved | meet"]
    for item in loads():
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(asked.engine, asked.allowed, asked.names))
            low, high, used = within(item, asked, answer)
            if program.functions(ticks, "CA27F.Union")["tuples"] != len(item.family.blocks) + used:
                fail(f"{item.name}, {asked.title()}: the solves aren't {used}")
            lines.append(" | ".join([item.name, str(item.union), asked.title(), *map(str, [low, high, used, program.functions(ticks, "CA13H.Store")["meet"]])]))
        for asked in plans_of(item):
            answer, ticks = program.work(item.family.text(asked.engine, asked.allowed, asked.names))
            if int(answer) != max(len(asked.names) - 1, 0) or program.functions(ticks, "CA27F.Union")["tuples"]:
                fail(f"{item.name}: {answer} hints, or something is solved")
            lines.append(f"{item.name} | - | {asked.title()} | {answer} hints, nothing solved")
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
        for asked in [*asked_of(item), *plans_of(item)]:
            request = item.family.text(asked.engine, asked.allowed, asked.names)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            if asked.engine != "p":
                within(item, asked, answer)
            plan.append((item.name, asked.title(), [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "order | allowed", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | order | allowed | requests | elapsed ms: median (range) | allocated MB | live MB")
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
