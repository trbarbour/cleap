#!/usr/bin/env python3
"""Step CA32D: a smaller upper limit for a union of many blocks, from what a block shares with any number of earlier ones. What is
printed is compared with an account that lists the rows of each block, for every allowance, and with CA31D's limits. The rule is also
compared for all families of five sets of four things. What the program does beyond CA31D's is counted, and both are timed
(doc/reports/REPORT-CA32D.md). Run by hand; the study's check covers agda/clients/CA32D and agda/test/refused/CA32D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32d/run.py record'         the same, but write agda/ca32d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca32d" / "recorded.txt"
MALFORMED: Final = ("a", "a 1", "a 0 1", "a 0 1 1 1 0", "q 0 1 1 1 0 0", "s", "s 1 2")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32d: {message}")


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

    def text(self, engine: str, allowed: int) -> str:
        return " ".join([engine, *map(str, [allowed, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())])])


@dataclass(frozen=True)
class Account:
    """From sets of tuples: the images of the blocks"""
    images: tuple[frozenset[Row], ...]

    def union(self) -> int:
        return len(frozenset[Row]().union(*self.images))

    def total(self) -> int:
        return sum(map(len, self.images))

    def shared(self, *names: int) -> int:
        return len(frozenset[Row].intersection(*(self.images[i] for i in names)))

    def two(self, earlier: tuple[int, ...], x: int) -> int:
        """The most that one or two earlier blocks hold of block x. This is the number itself, without an estimate."""
        one = max((self.shared(a, x) for a in earlier), default=0)
        return max([one, *(len((self.images[a] | self.images[b]) & self.images[x]) for a, b in combinations(earlier, 2))])

    def sums(self, some: tuple[int, ...], x: int) -> int:
        """From the tuples: one that is in r of these blocks and in x counts r, less one for each two of them."""
        counts = Counter(row for a in some for row in self.images[a] & self.images[x])
        return sum(r - comb(r, 2) for r in counts.values())

    def everyone(self, earlier: tuple[int, ...], x: int) -> int:
        return max(self.two(earlier, x), self.sums(earlier, x))

    def gaining(self, earlier: tuple[int, ...], x: int) -> int:
        """The last of the earlier blocks is looked at first."""
        taken: tuple[int, ...] = ()
        for a in reversed(earlier):
            if self.sums((*taken, a), x) > self.sums(taken, x):
                taken = (*taken, a)
        return max(self.two(earlier, x), self.sums(taken, x))

    def any_choice(self, earlier: tuple[int, ...], x: int) -> int:
        """The best that any choice of earlier blocks gives"""
        return max(self.sums(some, x) for size in range(len(earlier) + 1) for some in combinations(earlier, size))

    def highest(self, saved: Callable[[tuple[int, ...], int], int], order: tuple[int, ...]) -> int:
        return self.total() - sum(saved(order[:k], x) for k, x in enumerate(order))

    def most_often(self) -> int:
        """In how many blocks a tuple is, at most"""
        return max(Counter(row for image in self.images for row in image).values(), default=0)


def account(family: Family) -> Account:
    return Account(tuple(b.tuples() for b in family.blocks))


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


    # Lines and planes in a space of two or three directions, so that many blocks have nothing in common and one crosses many
    for _ in range(1500):
        directions, size = rng.randrange(2, 4), rng.randrange(4, 8)
        yield Family(2 * directions, tuple(plane(directions, 2, rng.randrange(directions), rng.randrange(4)) for _ in range(size)))


def plane(directions: int, bits: int, direction: int, number: int) -> Block:
    """Each direction has a coordinate of so many bits. This block shows all points with one number there."""
    width = directions * bits
    return Block(width, tuple(range(width)), tuple(Fixed(direction * bits + k, number >> k & 1) for k in range(bits)))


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
    for part in ("src", "clients", "ca32d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca32d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca32d" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(32)))
    every = program.path.parent / "all.tix"
    seen = Counter[str]()

    def printed(engine: str) -> list[list[int]]:
        return [[int(n) for n in line.split()] for line in program.ask([f.text(engine, f.everything()) for f in asked], every)]

    for family, before, everyone, gaining, trace, other, known in zip(asked, *map(printed, "bagtue"), strict=True):
        a = account(family)
        size, union, enough = len(family.blocks), a.union(), family.everything()
        first: dict[str, int] = {}
        for name, end, line in (("a", everyone, trace), ("g", gaining, other)):
            steps = list(zip(line[::2], line[1::2], strict=True))
            if len(steps) != enough + 1 or any(not low <= union <= high for low, high in steps):
                fail(f"{family.text(name, enough)}: {steps}; the number is {union}")
            low, high, spent, more = end
            if (low, high) != steps[-1] or spent != before[2] + before[3] or spent + more > enough or low < before[0] or high > before[1]:
                fail(f"{family.text(name, enough)}: {end}, the last step is {steps[-1]}, and CA31D says {before}")
            if high > union and a.most_often() <= 3:
                fail(f"{family.text(name, enough)}: {end}; no tuple is in four blocks, and the number is {union}")
            first[name] = steps[spent][1]
        # A name counts from the last block. The sets give the same three limits along the plan.
        order = tuple(size - 1 - name for name in known[3:])
        if sorted(order) != list(range(size)) or known[:3] != [a.highest(rule, order) for rule in (a.two, a.everyone, a.gaining)] or not known[0] >= known[1] >= known[2] >= union:
            fail(f"{family.text('e', enough)}: {known}; the sets give {[a.highest(rule, order) for rule in (a.two, a.everyone, a.gaining)]}")
        if everyone[0] < everyone[1] and everyone[1] != min(before[1], known[1]):
            fail(f"{family.text('a', enough)}: {everyone}, and with all triples {known}")
        seen["families"] += 1
        seen["allowances"] += 2 * (enough + 1)
        seen["with everything solved, along the plan: CA31D's limit isn't the number"] += known[0] > union
        seen["  with all earlier blocks it isn't either"] += known[1] > union
        seen["  with those that gain it isn't either"] += known[2] > union
        seen["  with the best choice for each block it isn't either"] += a.highest(a.any_choice, order) > union
        seen["  all earlier blocks are better than CA31D"] += known[1] < known[0]
        seen["  those that gain are better than all"] += known[2] < known[1]
        seen["  the best choice is better than those that gain"] += a.highest(a.any_choice, order) < known[2]
        seen["the programs: CA31D's upper limit isn't the number, with enough solves"] += before[1] > union
        seen["  the program with all earlier blocks doesn't end at it either"] += everyone[1] > union
        seen["  the program with those that gain doesn't end at it either"] += gaining[1] > union
        seen["  those that gain are worse than all, because of what isn't solved"] += gaining[1] > everyone[1]
        for name, end in (("all", everyone), ("those that gain", gaining)):
            seen[f"  {name}: triples are solved after CA31D's way"] += end[3] > 0
            seen[f"  {name}: and they make the upper limit smaller than without"] += end[3] > 0 and end[1] < first["a" if name == "all" else "g"]
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 7 blocks, with every number of solves from none to all pairs and triples: the number is always between the limits",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# All families of five sets of four things

SETS: Final = 16


def expected(first: int) -> list[int]:
    """The same as one line of the program, from the sets as numbers in binary: how many families begin with this set, for how many the
    three limits are the number, and for how many one is below another"""
    size = [n.bit_count() for n in range(SETS)]
    tally = [0] * 8

    def saved(earlier: tuple[int, ...], x: int) -> tuple[int, int, int]:
        two = max([0, *(size[a & x] for a in earlier), *(size[(a | b) & x] for a, b in combinations(earlier, 2))])
        everyone = sum(size[a & x] for a in earlier) - sum(size[a & b & x] for a, b in combinations(earlier, 2))
        gaining, taken = 0, list[int]()
        for a in reversed(earlier):
            if (gain := size[a & x] - sum(size[a & b & x] for b in taken)) > 0:
                gaining += gain
                taken.append(a)
        return two, max(two, everyone), max(two, gaining)

    def go(earlier: tuple[int, ...], union: int, limits: tuple[int, int, int]) -> None:
        if len(earlier) == 5:
            two, everyone, gaining = limits
            number = size[union]
            for k, holds in enumerate((True, two == number, everyone == number, gaining == number, everyone < two, gaining < everyone, everyone < gaining, min(limits) < number)):
                tally[k] += holds
            return
        for x in range(SETS):
            off = saved(earlier, x)
            go((*earlier, x), union | x, (limits[0] + size[x] - off[0], limits[1] + size[x] - off[1], limits[2] + size[x] - off[2]))

    go((first,), first, (size[first],) * 3)
    return tally


def five_sets(program: Program) -> list[str]:
    def one(first: int) -> list[int]:
        with tempfile.TemporaryDirectory() as name:
            return [int(n) for n in program.ask([f"s {first}"], Path(name) / "one.tix")[0].split()]

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        lines = list(pool.map(one, range(SETS)))
    for first, line in enumerate(lines):
        if line != (want := expected(first)):
            fail(f"s {first}: {line}, and the sets give {want}")
    names = ("families of five sets of four things, in the order given, with everything solved", "  CA31D's limit is the number", "  with all earlier sets it is",
             "  with those that gain it is", "  all earlier sets are better than CA31D", "  those that gain are better than all", "  all are better than those that gain", "  a limit is below the number")
    return [f"{name}: {sum(column)}" for name, column in zip(names, zip(*lines, strict=True), strict=True)]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int

    def allowances(self) -> list[int]:
        """None, all pairs, and all pairs and triples"""
        return [0, comb(len(self.family.blocks), 2), self.family.everything()]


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


def alone(size: int) -> Family:
    """Of 10 bits, each block says that one of them is 1. So each two blocks share a half of each."""
    return Family(10, tuple(Block(10, tuple(range(10)), (Fixed(i, 1),)) for i in range(size)))


def ring(size: int) -> Family:
    """The path, and one more block in which the counting names are all equal. It shares one count with each end."""
    width, blocks = steps(size - 1)
    return Family(width, (*blocks, Block(width, tuple(range(width)), tuple(Related(False, 4 + k, 5 + k) for k in range(size - 2)))))


def cells(size: int, rows: int) -> Family:
    """A table of 64 by 64. Some blocks show a row each, and then the others a column each."""
    return Family(12, (*(plane(2, 6, 1, i) for i in range(rows)), *(plane(2, 6, 0, i) for i in range(size - rows))))


def again(rows: int, columns: int, times: int) -> Family:
    """The same table. Each column is there several times."""
    return Family(12, (*(plane(2, 6, 1, i) for i in range(rows)), *(plane(2, 6, 0, i) for i in range(columns) for _ in range(times))))


def space(*numbers: int) -> Family:
    """16 by 16 by 16 points. Some blocks show a plane each, in three directions."""
    return Family(12, tuple(plane(3, 4, direction, i) for direction, number in enumerate(numbers) for i in range(number)))


def loads() -> Iterator[Load]:
    for size in (10, 40):
        yield Load(f"{size} blocks in a path", path(size), 16 * (size + 1))
        yield Load(f"{size} blocks in a ring", ring(size), 16 * size)
        yield Load(f"2 rows and {size - 2} columns", cells(size, 2), 128 + 62 * (size - 2))
        yield Load(f"{size // 2} rows and {size // 2} columns", cells(size, size // 2), 4096 - (64 - size // 2) ** 2)
        yield Load(f"{size} blocks with the same image", same(size), 256)
        third = (size + 2) // 3
        yield Load(f"{third} + {(size + 1) // 3} + {size // 3} planes", space(third, (size + 1) // 3, size // 3), 4096 - (16 - third) * (16 - (size + 1) // 3) * (16 - size // 3))
    yield Load("5 rows and 7 columns five times", again(5, 7, 5), 4096 - 59 * 57)
    yield Load("10 blocks with one bit each", alone(10), 2 ** 10 - 1)


def asked_of(item: Load) -> list[tuple[str, int]]:
    return [(engine, k) for k in item.allowances() for engine in "bag"]


def within(item: Load, engine: str, line: str) -> None:
    low, high = [int(n) for n in line.split()][:2]
    if not low <= item.union <= high:
        fail(f"{item.name}, {engine}: {line}; the number is {item.union}")


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Engines: b CA31D's limits, a those of this step with all earlier blocks, g with those that gain",
             "solved: pairs and triples, without the single blocks; by CA31D: of these, those solved by its way; meet: steps along names in CA13H's store;",
             "cells: looked up in the ledger; high: how often a high number of a triple is asked for; low: how often what is certain of one is",
             "request | the number | engine | allowed | lower | upper | solved | by CA31D | meet | cells | high | low"]
    for item in loads():
        for engine, allowed in asked_of(item):
            answer, ticks = program.work(item.family.text(engine, allowed))
            within(item, engine, answer)
            low, high, first, more = map(int, answer.split())
            solved = program.functions(ticks, "CA27F.Union")["tuples"] - len(item.family.blocks)
            ledger = program.functions(ticks, "CA30R.Ledger")
            if solved != first + more or solved > allowed:
                fail(f"{item.name}, {engine} {allowed}: {solved} pairs and triples are solved, and the program says {answer}")
            lines.append(" | ".join(map(str, [item.name, item.union, engine, allowed, low, high, solved, solved if engine == "b" else first, program.functions(ticks, "CA13H.Store")["meet"],
                                              ledger["look"], program.functions(ticks, "CA31D.Two")["possible"], ledger["certain"]])))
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
        for engine, allowed in asked_of(item):
            request = item.family.text(engine, allowed)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            within(item, engine, answer)
            plan.append((item.name, f"{engine} {allowed}", [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "engine and allowance", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | engine and allowance | requests | elapsed ms: median (range) | allocated MB | live MB")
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
                report = "\n".join([*compared(program), *five_sets(program), *counted(program)]) + "\n"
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
