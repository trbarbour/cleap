#!/usr/bin/env python3
"""Step CA29D: limits for the union of many blocks from a forest of pairs, compiled. What is printed is compared with an
account that lists the rows of each block and knows no classes, and what the program does is counted and timed
(doc/reports/REPORT-CA29D.md).
Run by hand; the study's check covers agda/clients/CA29D and agda/test/refused/CA29D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29d/run.py record'         the same, but write agda/ca29d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from itertools import combinations, product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29d" / "recorded.txt"
MALFORMED: Final = ("s", "s 1", "s 1 1", "s 1 1 1 1 0 0", "s 1 1 0 1 1 0", "s 1 2 0 1 0 0 2 1 0 0", "s 1 1 0 1 0 1 4 0", "s 1 1 0 1 0 0 0", "q 1 1 0 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29d: {message}")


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
    """The blocks in order. A block's parent is k for the k-th block before it, or 0 for none."""
    positions: int
    blocks: tuple[Block, ...]
    parents: tuple[int, ...]

    def __post_init__(self) -> None:
        if len(self.blocks) != len(self.parents) or any(not 0 <= k <= i for i, k in enumerate(self.parents)):
            raise ValueError("a parent isn't an earlier block")
        if any(len(b.selected) != self.positions for b in self.blocks):
            raise ValueError("the blocks aren't aligned")

    def edges(self) -> list[tuple[int, int]]:
        return [(i, i - k) for i, k in enumerate(self.parents) if k]

    def text(self, engine: str) -> str:
        return " ".join([engine, *map(str, [self.positions, len(self.blocks), *(n for k, b in zip(self.parents, self.blocks) for n in [k, *b.numbers()])])])


@dataclass(frozen=True)
class Account:
    """From sets of tuples: the sums, the union, and the two conditions of the theorems, by a search along edges and by counting"""
    singles: int
    edges: int
    pairs: int
    union: int
    connected: bool
    twice_at_most: bool

    def answer(self, engine: str) -> str:
        match engine:
            case "s": return spaced([self.singles, self.edges, self.pairs])
            case "u": return str(self.singles - self.edges)
            case "l": return str(max(0, self.singles - self.pairs))
            case _: return str(self.union)


def account(family: Family) -> Account:
    images = [b.tuples() for b in family.blocks]
    union = frozenset[Row]().union(*images)

    def linked(row: Row) -> bool:
        holders = {i for i, image in enumerate(images) if row in image}
        reached, new = set[int](), {min(holders)}
        while new:
            reached |= new
            new = {y for a, b in family.edges() for x, y in ((a, b), (b, a)) if x in reached and y in holders} - reached
        return reached == holders

    return Account(sum(map(len, images)), sum(len(images[a] & images[b]) for a, b in family.edges()), sum(len(a & b) for a, b in combinations(images, 2)),
                   len(union), all(map(linked, union)), all(sum(row in image for image in images) <= 2 for row in union))


def spaced(numbers: Iterable[int]) -> str:
    return " ".join(map(str, numbers))


def small(rng: random.Random) -> Iterator[Family]:
    # All triples of the blocks of two names with at most one condition that show the older name, in a chain
    conditions: list[Fixed | Related] = [Fixed(x, b) for x in range(2) for b in range(2)]
    conditions += [Related(d, x, y) for x in range(2) for y in range(2) for d in (False, True)]
    ones = [Block(2, (1,), ()), *(Block(2, (1,), (c,)) for c in conditions)]
    for a, b, c in product(ones, repeat=3):
        yield Family(1, (a, b, c), (0, 1, 1))

    def block(positions: int) -> Block:
        names = rng.randrange(1, 5)

        def condition() -> Fixed | Related:
            x, y = rng.randrange(names), rng.randrange(names)
            return Fixed(x, rng.randrange(2)) if rng.random() < .5 else Related(rng.random() < .5, x, y)

        return Block(names, tuple(rng.randrange(names) for _ in range(positions)), tuple(condition() for _ in range(rng.randrange(5))))

    for _ in range(5000):
        positions, size = rng.randrange(5), rng.randrange(7)
        yield Family(positions, tuple(block(positions) for _ in range(size)), tuple(rng.randrange(i + 1) if rng.random() < .3 else min(i, 1) for i in range(size)))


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
    for part in ("src", "clients", "ca29d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca29d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca29d" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(29)))
    accounts = [account(family) for family in asked]
    seen = Counter[str]()
    for family, a in zip(asked, accounts, strict=True):
        upper, exact_below = a.singles - a.edges, a.singles == a.union + a.pairs
        if not a.singles - a.pairs <= a.union <= upper or (upper == a.union) != a.connected or exact_below != a.twice_at_most:
            fail(f"{family}: the account disagrees with a theorem: {a}")
        seen["families"] += 1
        seen["  the upper limit is the number: the blocks of each tuple are connected"] += a.connected
        seen["  the lower limit is the number: no tuple in three blocks"] += a.twice_at_most
        seen["  neither is"] += not a.connected and not a.twice_at_most
        seen["  the lower limit stops at zero, and the number isn't zero"] += a.singles <= a.pairs and a.union > 0
        seen["  with an empty block beside one that isn't"] += a.union > 0 and any(not b.tuples() for b in family.blocks)
        seen["  with a block that has no parent, after the first"] += 0 in family.parents[1:]
    every = program.path.parent / "all.tix"
    for engine in "sulet":
        for family, a, got in zip(asked, accounts, program.ask([family.text(engine) for family in asked], every), strict=True):
            if got != a.answer(engine):
                fail(f"{family.text(engine)}: the program prints {got}; expected {a.answer(engine)}")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} families of blocks: the sums, both limits, the exact number from all choices, and from all rows",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    family: Family
    account: Account


def chained(positions: int, blocks: list[Block]) -> Family:
    return Family(positions, tuple(blocks), tuple(min(i, 1) for i in range(len(blocks))))


def path(size: int) -> Family:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return chained(width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)])


def same(size: int) -> Family:
    """8 names are shown and 8 hidden. Each block ties its hidden names to the shown ones in its own way, and the images are the same."""
    return chained(8, [Block(16, tuple(range(8, 16)), tuple(Related(bool(i >> x & 1), x, x + 8) for x in range(8))) for i in range(size)])


def loads() -> Iterator[Load]:
    for size in (3, 6, 10, 20, 40):
        engines = "ule" if size <= 10 else "ul"
        edges, pairs = size - 1, size * (size - 1) // 2
        # The numbers are worked out by hand, not from rows.
        yield Load(f"{size} blocks in a path", engines + "t" * (size <= 6), path(size), Account(32 * size, 16 * edges, 16 * edges, 16 * (size + 1), True, True))
        yield Load(f"{size} blocks with the same image", engines, same(size), Account(256 * size, 256 * edges, 256 * pairs, 256, True, False))


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Asked for: u the upper limit from the forest, l the lower limit from all pairs, e the exact number from all choices, t the",
             "union from all rows. solves: blocks and joint blocks counted; tell and meet: conditions told to CA13H's store, and its steps along names;",
             "classes: steps of CA24K's count; look: names looked up in rows",
             "request | engine | answer | solves | tell | meet | classes | look"]
    for item in loads():
        size = len(item.family.blocks)
        solves = {"u": size + len(item.family.edges()), "l": size + size * (size - 1) // 2, "e": 2 ** size - 1, "t": 0}
        for engine in item.engines:
            answer, ticks = program.work(item.family.text(engine))
            if answer != item.account.answer(engine):
                fail(f"{item.name}, {engine}: {answer}; expected {item.account.answer(engine)}")
            solved = program.functions(ticks, "CA27F.Union")["tuples"]
            if solved != solves[engine]:
                fail(f"{item.name}, {engine}: {solved} solves; expected {solves[engine]}")
            store = program.functions(ticks, "CA13H.Store")
            cells = (solved, store["tell"], store["meet"], program.functions(ticks, "CA24K.Classes")["classes"], program.functions(ticks, "CA13H.Language")["look"])
            lines.append(" | ".join([item.name, engine, answer, *map(str, cells)]))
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
        for engine in item.engines:
            plan.append((item.name, engine, [item.family.text(engine)], [item.account.answer(engine)]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "engine", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | engine | requests | elapsed ms: median (range) | allocated MB | live MB")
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
