#!/usr/bin/env python3
"""Step CA30R: both limits for a union of many blocks, with a fixed number of solves. What is printed is compared with an
account that lists the rows of each block, for every allowance, and what the program does is counted and timed
(doc/reports/REPORT-CA30R.md). Run by hand; the study's check covers agda/clients/CA30R and agda/test/refused/CA30R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30r/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30r/run.py record'         the same, but write agda/ca30r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30r/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30r" / "recorded.txt"
MALFORMED: Final = ("b", "b 1", "b 0 1", "b 0 1 1 1 0", "q 0 1 1 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30r: {message}")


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


type Forest = tuple[tuple[int, int], ...]


def joined(size: int, edges: Iterable[tuple[int, int]]) -> list[int] | None:
    """For each block the group it is in, or nothing if an edge closes a cycle"""
    group = list(range(size))
    for a, b in edges:
        x, y = group[a], group[b]
        if x == y:
            return None
        group = [x if g == y else g for g in group]
    return group


@cache
def forests(size: int) -> list[Forest]:
    """All of them, from all sets of pairs. For 6 blocks there are 32,768 sets."""
    pairs = list(combinations(range(size), 2))
    return [edges for k in range(max(size, 1)) for edges in combinations(pairs, k) if joined(size, edges) is not None]


@dataclass(frozen=True)
class Account:
    """From sets of tuples: the number of each block, the union, the weight of the heaviest forest, and the sum of all pairs"""
    numbers: tuple[int, ...]
    union: int
    best: int
    pairs: int


def account(family: Family) -> Account:
    images = [b.tuples() for b in family.blocks]
    pairs = {(a, b): len(images[a] & images[b]) for a, b in combinations(range(len(images)), 2)}
    return Account(tuple(map(len, images)), len(frozenset[Row]().union(*images)), max(sum(pairs[e] for e in edges) for edges in forests(len(images))), sum(pairs.values()))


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
    for part in ("src", "clients", "ca30r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca30r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca30r" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(29)))
    accounts = [account(family) for family in asked]
    every = program.path.parent / "all.tix"
    seen = Counter[str]()

    def printed(engine: str) -> list[list[int]]:
        return [[int(n) for n in line.split()] for line in program.ask([f.text(engine, f.everything()) for f in asked], every)]

    traces, ends, apart = printed("t"), printed("b"), printed("d")
    for family, a, trace, end, separate in zip(asked, accounts, traces, ends, apart, strict=True):
        steps = list(zip(trace[::2], trace[1::2], strict=True))
        total, enough = sum(a.numbers), family.everything()
        if len(steps) != enough + 1 or any(not low <= a.union <= high for low, high in steps):
            fail(f"{family.text('t', enough)}: {steps}; the number is {a.union}")
        low, high = steps[0]
        if high != total or low < max(a.numbers, default=0):
            fail(f"{family.text('t', enough)}: {steps[0]} before the first pair; the blocks have {a.numbers}")
        if (end[0], end[1]) != steps[-1] or end[2] > enough:
            fail(f"{family.text('b', enough)}: {end}, and the last step is {steps[-1]}")
        low, high = steps[-1]
        if low < high and high != total - a.best or low < separate[0] or high > separate[1]:
            fail(f"{family.text('b', enough)}: {steps[-1]}; the best forest gives {total - a.best}, and CA30D and CA30E {separate}")
        used = end[2]
        seen["families"] += 1
        seen["allowances"] += len(steps)
        seen["  the limits meet before anything is solved"] += steps[0][0] == steps[0][1]
        seen["  they meet with enough solves"] += low == high
        seen["  they meet, and pairs are left unsolved"] += low == high and used < comb(len(family.blocks), 2)
        seen["  triples are solved"] += used > comb(len(family.blocks), 2)
        seen["  the lower limit is above CA30D's"] += low > separate[0]
        seen["  the lower limit isn't the number"] += low < a.union
        seen["  one more solve makes the lower limit smaller"] += any(x[0] > y[0] for x, y in zip(steps, steps[1:]))
        seen["  one more solve makes the upper limit larger"] += any(x[1] < y[1] for x, y in zip(steps, steps[1:]))
        seen["  the sum of the blocks isn't the number, so unsolved pairs can't count as empty for the lower limit"] += total > a.union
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
        """None, one for each further block, a fifth of the pairs, all pairs, and all pairs and triples"""
        size = len(self.family.blocks)
        return sorted({0, size - 1, max(size - 1, comb(size, 2) // 5), comb(size, 2), self.family.everything()})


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


def loads() -> Iterator[Load]:
    for size in (10, 20, 40):
        yield Load(f"{size} blocks in a path", path(size), 16 * (size + 1))
        yield Load(f"{size} blocks, the last holds the others", hub(size), 2 ** (size + 4))
        yield Load(f"{size} blocks with the same image", same(size), 256)
    for size in (3, 6, 10):
        yield Load(f"{size} blocks with one bit each", alone(size), 2 ** 10 - 2 ** (10 - size))


def asked_of(item: Load) -> list[tuple[str, int]]:
    """Both limits and CA30E's upper limit with each allowance, and CA30E and then CA30D with all pairs"""
    pairs = comb(len(item.family.blocks), 2)
    return [(engine, k) for engine in "bu" for k in item.allowances() if engine == "b" or k <= pairs] + [("d", pairs)]


def within(item: Load, engine: str, line: str) -> None:
    numbers = [int(n) for n in line.split()]
    low, high = (0, numbers[0]) if engine == "u" else (numbers[0], numbers[1])
    if not low <= item.union <= high:
        fail(f"{item.name}, {engine}: {line}; the number is {item.union}")


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Engines: b both limits, u CA30E's upper limit alone, d CA30E's upper limit and then CA30D's lower limit",
             "solved: pairs and triples, without the single blocks; meet: steps along names in CA13H's store",
             "request | the number | engine | allowed | lower | upper | solved | meet"]
    for item in loads():
        for engine, allowed in asked_of(item):
            answer, ticks = program.work(item.family.text(engine, allowed))
            within(item, engine, answer)
            # `d` numbers the single blocks once for each limit.
            solved = program.functions(ticks, "CA27F.Union")["tuples"] - (2 if engine == "d" else 1) * len(item.family.blocks)
            numbers = answer.split()
            if engine == "b" and solved != int(numbers[2]) or engine != "d" and solved > allowed:
                fail(f"{item.name}, {engine} {allowed}: {solved} pairs and triples are solved, and the program says {answer}")
            low, high = ("-", numbers[0]) if engine == "u" else (numbers[0], numbers[1])
            lines.append(" | ".join([item.name, str(item.union), engine, str(allowed), low, high, str(solved), str(program.functions(ticks, "CA13H.Store")["meet"])]))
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
