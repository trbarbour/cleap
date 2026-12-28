#!/usr/bin/env python3
"""Step CA31D: a smaller upper limit for a union of many blocks, from what a block shares with two earlier ones. What is printed
is compared with an account that lists the rows of each block, for every allowance, and with CA30R's limits. What the program does
beyond CA30R's is counted, and both are timed (doc/reports/REPORT-CA31D.md). Run by hand; the study's check covers
agda/clients/CA31D and agda/test/refused/CA31D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31d/run.py record'         the same, but write agda/ca31d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca31d" / "recorded.txt"
MALFORMED: Final = ("m", "m 1", "m 0 1", "m 0 1 1 1 0", "q 0 1 1 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31d: {message}")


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

    def saved(self, earlier: tuple[int, ...], x: int) -> int:
        """The most that one or two earlier blocks hold of block x. This is the number itself, without an estimate."""
        one = max((self.shared(a, x) for a in earlier), default=0)
        return max([one, *(len((self.images[a] | self.images[b]) & self.images[x]) for a, b in combinations(earlier, 2))])

    def highest(self, order: tuple[int, ...]) -> int:
        return self.total() - sum(self.saved(order[:k], x) for k, x in enumerate(order))

    def one_parent(self) -> int:
        """The limit of the heaviest forest: the heaviest edges first, unless they close a cycle"""
        group = list(range(len(self.images)))
        weight = 0
        for w, a, b in sorted(((self.shared(a, b), a, b) for a, b in combinations(range(len(self.images)), 2)), reverse=True):
            x, y = group[a], group[b]
            if x != y:
                weight += w
                group = [x if g == y else g for g in group]
        return self.total() - weight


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
    for part in ("src", "clients", "ca31d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca31d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca31d" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(31)))
    every = program.path.parent / "all.tix"
    seen = Counter[str]()

    def printed(engine: str) -> list[list[int]]:
        return [[int(n) for n in line.split()] for line in program.ask([f.text(engine, f.everything()) for f in asked], every)]

    for family, trace, end, before, known in zip(asked, printed("t"), printed("m"), printed("b"), printed("e"), strict=True):
        a = account(family)
        size, union, enough = len(family.blocks), a.union(), family.everything()
        steps = list(zip(trace[::2], trace[1::2], strict=True))
        if len(steps) != enough + 1 or any(not low <= union <= high for low, high in steps):
            fail(f"{family.text('t', enough)}: {steps}; the number is {union}")
        low, high, first, more = end
        if (low, high) != steps[-1] or first != before[2] or first + more > enough or low < before[0] or high > before[1]:
            fail(f"{family.text('m', enough)}: {end}, the last step is {steps[-1]}, and CA30R says {before}")
        # A name counts from the last block.
        order = tuple(size - 1 - name for name in known[2:])
        if sorted(order) != list(range(size)) or known[1] != a.highest(order) or known[1] > a.one_parent():
            fail(f"{family.text('e', enough)}: {known}; the sets give {a.highest(order)}, and one parent {a.one_parent()}")
        if low < high and high != known[1]:
            fail(f"{family.text('m', enough)}: {end}, and with all triples {known}")
        if size <= 3 and high != union:
            fail(f"{family.text('m', enough)}: {end}; there are {size} blocks, and the number is {union}")
        best = min(map(a.highest, permutations(range(size))))
        seen["families"] += 1
        seen["allowances"] += len(steps)
        seen["CA30R's upper limit isn't the number, with enough solves"] += before[1] > union
        seen["  this step's isn't either"] += high > union
        seen["  of these, another order of the blocks would give the number"] += high > union and best == union
        seen["  of these, no order gives it"] += high > union and best > union
        seen["triples are solved after CA30R's way"] += more > 0
        seen["  and they make the upper limit smaller than without"] += more > 0 and high < steps[first][1]
        seen["  the most of them in one family, of up to 20"] = max(seen["  the most of them in one family, of up to 20"], more)
        seen["  the triples of all plans in these families"] += comb(size, 3) if more else 0
        seen["  of which are solved after CA30R's way"] += more
        seen["one more solve makes the upper limit larger"] += any(x[1] < y[1] for x, y in zip(steps, steps[1:]))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 6 blocks, with every number of solves from none to all pairs and triples: the number is always between the limits",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    union: int

    def allowances(self) -> list[int]:
        """None, one for each further block, all pairs, and all pairs and triples"""
        size = len(self.family.blocks)
        return sorted({0, size - 1, comb(size, 2), self.family.everything()})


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
    def fixed(start: int, number: int) -> Block:
        return Block(12, tuple(range(12)), tuple(Fixed(start + k, number >> k & 1) for k in range(6)))
    return Family(12, (*(fixed(6, i) for i in range(rows)), *(fixed(0, i) for i in range(size - rows))))


def sums(odd: bool) -> Family:
    """The two families of CA31D.Controls that have the same numbers"""
    return Family(3, tuple(Block(3, (0, 1, 2), (says,)) for says in (Fixed(2, 1), Related(True, 2, 1), Related(True, 1, 0), Fixed(0, int(not odd)))))


def loads() -> Iterator[Load]:
    for size in (10, 40):
        yield Load(f"{size} blocks in a path", path(size), 16 * (size + 1))
        yield Load(f"{size} blocks in a ring", ring(size), 16 * size)
        yield Load(f"2 rows and {size - 2} columns", cells(size, 2), 128 + 62 * (size - 2))
        yield Load(f"{size // 2} rows and {size // 2} columns", cells(size, size // 2), 4096 - (64 - size // 2) ** 2)
        yield Load(f"{size} blocks, the last holds the others", hub(size), 2 ** (size + 4))
        yield Load(f"{size} blocks with the same image", same(size), 256)
    for size in (3, 6, 10):
        yield Load(f"{size} blocks with one bit each", alone(size), 2 ** 10 - 2 ** (10 - size))
    yield Load("4 blocks, even sums", sums(False), 7)
    yield Load("4 blocks, odd sums", sums(True), 8)


def asked_of(item: Load) -> list[tuple[str, int]]:
    return [(engine, k) for k in item.allowances() for engine in "bm"]


def within(item: Load, engine: str, line: str) -> None:
    low, high = [int(n) for n in line.split()][:2]
    if not low <= item.union <= high:
        fail(f"{item.name}, {engine}: {line}; the number is {item.union}")


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Engines: b CA30R's limits, m those of this step, with what it does beyond CA30R's in the last four columns",
             "solved: pairs and triples, without the single blocks; meet: steps along names in CA13H's store; cells: looked up in the ledger;",
             "triples more: solved after CA30R's way; triples asked: how often a high number of a triple is asked for, and a low one",
             "request | the number | engine | allowed | lower | upper | solved | meet | cells | triples more | high asked | low asked | cells more"]
    for item in loads():
        for allowed in item.allowances():
            cells_before = low_before = 0
            for engine in "bm":
                answer, ticks = program.work(item.family.text(engine, allowed))
                within(item, engine, answer)
                numbers = [int(n) for n in answer.split()]
                solved = program.functions(ticks, "CA27F.Union")["tuples"] - len(item.family.blocks)
                ledger, two = program.functions(ticks, "CA30R.Ledger"), program.functions(ticks, "CA31D.Two")
                if solved != sum(numbers[2:]) or solved > allowed:
                    fail(f"{item.name}, {engine} {allowed}: {solved} pairs and triples are solved, and the program says {answer}")
                row = [item.name, item.union, engine, allowed, *numbers[:2], solved, program.functions(ticks, "CA13H.Store")["meet"], ledger["look"]]
                if engine == "b":
                    cells_before, low_before = ledger["look"], ledger["certain"]
                    lines.append(" | ".join([*map(str, row), "-", "-", "-", "-"]))
                else:
                    lines.append(" | ".join(map(str, [*row, numbers[3], two["possible"], ledger["certain"] - low_before, ledger["look"] - cells_before])))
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
