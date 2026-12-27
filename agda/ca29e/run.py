#!/usr/bin/env python3
"""Step CA29E: three blocks with the empty joint blocks skipped, compiled. What is printed is compared with an account that lists
the rows of each block and knows no classes, and what the program does is counted and timed (doc/reports/REPORT-CA29E.md).
Run by hand; the study's check covers agda/clients/CA29E and agda/test/refused/CA29E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29e/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29e/run.py record'         the same, but write agda/ca29e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29e/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29e" / "recorded.txt"
MALFORMED: Final = ("u", "u 1", "u 1 1 0 0 1 0 0", "u 1 1 1 0 1 0 0 1 0 0", "u 1 1 0 1 4 0 1 0 0 1 0 0", "u 1 1 0 1 2 0 1 0 0 1 0 0 1 0 0", "u 1 1 0 0 1 0 0 1 0 0 0", "q 1 1 0 0 1 0 0 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29e: {message}")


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


type Three = tuple[Block, Block, Block]


def text(engine: str, blocks: Three) -> str:
    return " ".join([engine, *map(str, [len(blocks[0].selected), *(n for b in blocks for n in b.numbers())])])


def spaced(numbers: Iterable[int]) -> str:
    return " ".join(map(str, numbers))


def small(rng: random.Random) -> Iterator[Three]:
    # All triples of the blocks of two names with at most one condition that show the older name
    conditions: list[Fixed | Related] = [Fixed(x, b) for x in range(2) for b in range(2)]
    conditions += [Related(d, x, y) for x in range(2) for y in range(2) for d in (False, True)]
    ones = [Block(2, (1,), ()), *(Block(2, (1,), (c,)) for c in conditions)]
    yield from product(ones, repeat=3)

    def block(positions: int) -> Block:
        names = rng.randrange(1, 5)

        def condition() -> Fixed | Related:
            x, y = rng.randrange(names), rng.randrange(names)
            return Fixed(x, rng.randrange(2)) if rng.random() < .4 else Related(rng.random() < .5, x, y)

        return Block(names, tuple(rng.randrange(names) for _ in range(positions)), tuple(condition() for _ in range(rng.randrange(4))))

    for _ in range(6000):
        positions = rng.randrange(4)
        yield block(positions), block(positions), block(positions)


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
    for part in ("src", "clients", "ca29e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca29e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca29e" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def seven(blocks: Three) -> list[int]:
    a, b, c = (block.tuples() for block in blocks)
    return [len(s) for s in (a, b, c, a & b, a & c, b & c, a & b & c)]


def union(n: list[int]) -> int:
    return sum(n[:3]) - sum(n[3:6]) + n[6]


def needed(n: list[int]) -> list[bool]:
    """Which of the seven must be solved: a pair unless one of its blocks is empty, and the triple unless a pair is"""
    return [True, True, True, bool(n[0] and n[1]), bool(n[0] and n[2]), bool(n[1] and n[2]), bool(n[3] and n[4] and n[5])]


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(29)))
    numbers = [seven(blocks) for blocks in asked]
    for blocks, n in zip(asked, numbers, strict=True):
        if union(n) != len(frozenset[Row]().union(*(b.tuples() for b in blocks))):
            fail(f"{blocks}: the account is wrong")
    solved = Counter(sum(needed(n)) for n in numbers)
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([text(engine, blocks) for blocks in asked], every)

    wanted = {"u": [spaced([*n, union(n)]) for n in numbers], "w": [str(sum(needed(n))) for n in numbers]}
    wanted["v"] = wanted["u"]
    for engine, want in wanted.items():
        for blocks, got, expected in zip(asked, ask(engine), want, strict=True):
            if got != expected:
                fail(f"{text(engine, blocks)}: the program prints {got}; expected {expected}")
    wrong = sum(got != str(union(n)) for got, n in zip(ask("x"), numbers, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    empty_triple = sum(all(n[3:6]) and not n[6] for n in numbers)
    if not wrong or not empty_triple or set(solved) != {3, 4, 6, 7}:
        fail(f"the cases are too weak: {solved}")
    return [f"compared: {len(asked)} triples of blocks: the seven numbers, the union, and how many of the seven are solved",
            *(f"  {k} solved: {solved[k]}" for k in sorted(solved)),
            f"  all seven solved, and the triple is empty: {empty_triple}",
            f"noticed: a second pair skipped because the first one is empty, in {wrong} triples",
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    name: str
    blocks: Three
    numbers: tuple[int, int, int, int, int, int, int]

    def want(self) -> str:
        return spaced([*self.numbers, union(list(self.numbers))])


def loads() -> Iterator[Load]:
    """The numbers are worked out by hand, not from rows."""
    def one(width: int, *says: Fixed | Related) -> Block:
        return Block(width, tuple(range(width)), says)

    for width in (8, 32, 64):
        half, quarter = 2 ** (width - 1), 2 ** (width - 2)
        true, other, differ = Fixed(0, 1), Fixed(1, 1), Related(True, 0, 1)
        never = Fixed(0, 0)
        yield Load(f"{width} names, the same image", (one(width, true),) * 3, (half,) * 7)
        yield Load(f"{width} names, each two share, all three don't", (one(width, true), one(width, other), one(width, differ)), (half, half, half, quarter, quarter, quarter, 0))
        yield Load(f"{width} names, the first pair is empty", (one(width, true), one(width, never), one(width, other)), (half, half, half, 0, quarter, quarter, 0))
        yield Load(f"{width} names, no two share", (one(width, true, other), one(width, true, Fixed(1, 0)), one(width, never)), (quarter, quarter, half, 0, 0, 0, 0))
        yield Load(f"{width} names, the first block is empty", (one(width, true, never), one(width, true), one(width, other)), (0, half, half, 0, 0, quarter, 0))
        yield Load(f"{width} names, two blocks are empty", (one(width, true, never), one(width, true, never), one(width, other)), (0, 0, half, 0, 0, 0, 0))


ENGINES: Final = "uv"


def counted(program: Program) -> list[str]:
    lines = ["what one request does. u solves all seven, v skips the empty ones. solves: blocks and joint blocks counted; names and conditions: of what is",
             "solved in all; tell and meet: conditions told to CA13H's store, and its steps along names; classes: steps of CA24K's count",
             "request | engine | solves | names | conditions | tell | meet | classes"]
    for item in loads():
        a, b, c = item.blocks
        j = len(a.selected)
        groups = ((a,), (b,), (c,), (a, b), (a, c), (b, c), (a, b, c))
        for engine in ENGINES:
            answer, ticks = program.work(text(engine, item.blocks))
            if answer != item.want():
                fail(f"{item.name}, {engine}: {answer}; expected {item.want()}")
            chosen = [g for g, need in zip(groups, needed(list(item.numbers)), strict=True) if need or engine == "u"]
            solved = program.functions(ticks, "CA27F.Union")["tuples"]
            if solved != len(chosen):
                fail(f"{item.name}, {engine}: {solved} solves; expected {len(chosen)}")
            names, says = sum(x.names for g in chosen for x in g), sum(j * (len(g) - 1) + sum(len(x.says) for x in g) for g in chosen)
            store = program.functions(ticks, "CA13H.Store")
            lines.append(" | ".join([item.name, engine, *map(str, (solved, names, says, store["tell"], store["meet"], program.functions(ticks, "CA24K.Classes")["classes"]))]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"
REPEATED: Final = 20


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
        for engine in ENGINES:
            plan.append((item.name, engine, [text(engine, item.blocks)] * REPEATED, [item.want()] * REPEATED))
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
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | engine | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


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
