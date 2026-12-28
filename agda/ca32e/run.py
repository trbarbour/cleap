#!/usr/bin/env python3
"""Step CA32E: pairs of blocks that are proved to be apart without a solve. The proofs found are compared with an account that lists the
rows of each block, the limits with the number of the union, and what the program does is counted and timed
(doc/reports/REPORT-CA32E.md). Run by hand; the study's check covers agda/clients/CA32E and agda/test/refused/CA32E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32e/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32e/run.py record'         the same, but write agda/ca32e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32e/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from dataclasses import dataclass, replace
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca32e" / "recorded.txt"
MALFORMED: Final = ("x", "x 0", "x 0 1 1 1 0 0 1 1 1 0 0", "x 0 1 1 0 0 1 1 1 0 0", "x 0 1 1 2 0 1 1 5 1 1 1 0 0", "x 0 1 1 0 1 5 1 1 1 0 0 7", "q 0 1 1 0 1 5 1 1 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32e: {message}")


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

    def text(self, asked: "Asked") -> str:
        numbers = [asked.period, len(asked.parts), *asked.parts, 2 * len(asked.hints), *(x for h in asked.hints for x in h), self.positions, *asked.weights,
                   self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers())]
        return " ".join([asked.engine, *map(str, numbers)])

    def named(self) -> tuple[Block, ...]:
        """A block's name counts from the newest one."""
        return tuple(reversed(self.blocks))


@dataclass(frozen=True)
class Asked:
    engine: str
    period: int
    parts: tuple[int, ...]
    hints: tuple[tuple[int, int], ...]
    weights: tuple[int, ...]

    def title(self) -> str:
        given = f"{len(self.parts)} x {self.parts[0]}" if self.parts else "tests only"
        return f"{self.engine} | {given}"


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
    for part in ("src", "clients", "ca32e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca32e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca32e" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int


def seen_after(line: str) -> tuple[int, list[Seen]]:
    """How many pairs have a proof, and then each part"""
    proved, *numbers = [int(n) for n in line.split()]
    return proved, [Seen(*numbers[i:i + 4]) for i in range(0, len(numbers), 4)]


type Pairs = frozenset[tuple[int, int]]


def pairs_in(line: str) -> Pairs:
    count, *names = [int(n) for n in line.split()]
    found = frozenset(zip(names[::2], names[1::2], strict=True))
    if len(found) != count or 2 * count != len(names):
        fail(f"a pair comes twice: {line}")
    return found


# An account of the two tests, from the text of the conditions

def fixed(block: Block) -> tuple[int | None, ...]:
    """The bit that the first condition of the form "is 0" or "is 1" gives to the name at each position"""
    return tuple(next((c.bit for c in block.says if isinstance(c, Fixed) and c.name == x), None) for x in block.selected)


def by_position(family: Family) -> Pairs:
    marks = [fixed(b) for b in family.named()]
    return frozenset((a, b) for a, b in combinations(range(len(marks)), 2) if any({p, q} == {0, 1} for p, q in zip(marks[a], marks[b], strict=True)))


def by_weight(family: Family, weights: tuple[int, ...]) -> Pairs:
    ends = [(sum(w for w, m in zip(weights, fixed(b), strict=True) if m == 1), sum(w for w, m in zip(weights, fixed(b), strict=True) if m != 0)) for b in family.named()]
    return frozenset((a, b) for a, b in combinations(range(len(ends)), 2) if ends[a][1] < ends[b][0] or ends[b][1] < ends[a][0])


def compared(program: Program) -> list[str]:
    rng = random.Random(41)
    asked = list(small(random.Random(31)))
    every = program.path.parent / "all.tix"
    amounts = Counter[str]()

    def some_hints(size: int) -> tuple[tuple[int, int], ...]:
        return tuple((rng.randrange(size), rng.randrange(size)) for _ in range(rng.randrange(6))) if size else ()

    extra = [(some_hints(len(f.blocks)), tuple(rng.randrange(4) for _ in range(f.positions))) for f in asked]

    def printed(engine: str, period: int) -> list[str]:
        return program.ask([f.text(Asked(engine, period, (1,) * f.everything(), h, w)) for f, (h, w) in zip(asked, extra, strict=True)], every)

    proofs = {engine: [pairs_in(line) for line in printed(engine, 0)] for engine in "pv"}
    for i, (family, (_, weights)) in enumerate(zip(asked, extra, strict=True)):
        images = [b.tuples() for b in family.named()]
        apart = {(a, b) for a, b in combinations(range(len(images)), 2) if not images[a] & images[b]}
        position, weight = proofs["p"][i], proofs["v"][i]
        if position != by_position(family) or weight != by_weight(family, weights) or not weight <= position <= apart:
            fail(f"{family}, weights {weights}: {position} and {weight}, and apart are {apart}")
        amounts["families"] += 1
        amounts["pairs"] += comb(len(images), 2)
        amounts["  apart"] += len(apart)
        amounts["  apart, and neither block is empty"] += sum(bool(images[a] and images[b]) for a, b in apart)
        amounts["  proved by position"] += len(position)
        amounts["    and neither block is empty"] += sum(bool(images[a] and images[b]) for a, b in position)
        amounts["  proved by random weights"] += len(weight)
    for period in (0, 1):
        runs = {engine: [seen_after(line) for line in printed(engine, period)] for engine in "nxw"}
        looks = "looks between the rounds" if period == 0 else "a look after each solve"
        for i, family in enumerate(asked):
            union = len(frozenset[Row]().union(*(b.tuples() for b in family.blocks)))
            for engine, proof in (("n", None), ("x", "p"), ("w", "v")):
                proved, steps = runs[engine][i]
                if proved != (len(proofs[proof][i]) if proof else 0) or len(steps) != family.everything() + 1:
                    fail(f"{family}, {engine}: {proved}, {steps}")
                if any(not s.low <= union <= s.high or s.paid + s.left != k for k, s in enumerate(steps)) or any(s.low > t.low or s.high < t.high for s, t in zip(steps, steps[1:])):
                    fail(f"{family}, {engine}, checkpoints {period}: {steps}, and the number is {union}")
                amounts[f"{looks}, {engine}: solves paid"] += steps[-1].paid
                amounts[f"{looks}, {engine}: the number is known in the end"] += steps[-1].low == steps[-1].high
                amounts[f"{looks}, {engine}: the number is known without a solve"] += steps[0].low == steps[0].high
            before, after = runs["n"][i][1], runs["x"][i][1]
            amounts[f"{looks}: fewer solves with proofs by position than without tests"] += after[-1].paid < before[-1].paid
            amounts[f"{looks}: more solves"] += after[-1].paid > before[-1].paid
            amounts[f"{looks}: the last limits are wider with proofs than without"] += after[-1].low < before[-1].low or after[-1].high > before[-1].high
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} families of up to 6 blocks, with random hints and weights. Engines: n without tests, x by position, w by weight",
            *(f"{name}: {amount}" for name, amount in amounts.items()), f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows. `row` has the places of the blocks along the path, if there is one."""
    name: str
    family: Family
    union: int
    row: tuple[int, ...]
    weights: tuple[int, ...]

    def parts(self) -> tuple[int, ...]:
        """One solve for each further block, as often as all pairs need"""
        one = len(self.family.blocks) - 1
        return (one,) * -(-comb(one + 1, 2) // one)

    def hints(self) -> tuple[tuple[int, int], ...]:
        """Neighbours along the row, by name"""
        last = len(self.family.blocks) - 1
        return tuple((last - a, last - b) for a, b in zip(self.row, self.row[1:]))


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def path(size: int) -> Family:
    width, blocks = steps(size)
    return Family(width, tuple(blocks))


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


def changed(family: Family, places: list[int]) -> Family:
    """Block i goes to place places[i]."""
    blocks = list(family.blocks)
    for i, place in enumerate(places):
        blocks[place] = family.blocks[i]
    return Family(family.positions, tuple(blocks))


def loads() -> Iterator[Load]:
    places = list(range(40))
    random.Random(7).shuffle(places)
    counting = (0,) * 4 + (1,) * 40
    yield Load("40 blocks in a path", path(40), 16 * 41, tuple(range(40)), counting)
    yield Load("40 blocks in a path, changed round", changed(path(40), places), 16 * 41, tuple(places), counting)
    yield Load("40 blocks in a ring", ring(40), 16 * 40, (*range(40), 0), (0,) * 4 + (1,) * 39)
    yield Load("20 rows and 20 columns", cells(40, 20), 4096 - 44 ** 2, (), (0,) * 6 + tuple(2 ** k for k in range(6)))
    yield Load("40 blocks with two images", two(40), 512, (), (0,) * 8 + (1,))
    yield Load("10 blocks with one bit each", alone(10), 2 ** 10 - 1, (), (1,) * 10)


def asked_of(item: Load) -> list[Asked]:
    """Without tests and with either kind, with a look after each part's number of solves; and only the tests"""
    one = item.parts()[0]
    return [*(Asked(engine, one, item.parts(), item.hints(), item.weights) for engine in "nxw"), *(Asked(engine, 0, (), (), item.weights) for engine in "pv")]


def within(item: Load, asked: Asked, line: str) -> tuple[int, list[Seen]]:
    if asked.engine in "pv":
        found = pairs_in(line)
        if found != (by_position(item.family) if asked.engine == "p" else by_weight(item.family, item.weights)):
            fail(f"{item.name}: {line}")
        return len(found), []
    proved, steps = seen_after(line)
    if any(not s.low <= item.union <= s.high for s in steps):
        fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    return proved, steps


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Engines: n without tests, x by position, w by weight, with a look after each part's number of solves; p, v only the tests",
             "proved: pairs with a proof, of all pairs; solved: pairs and triples; known after: solves after which the limits are those of the end;",
             "marks: how often a name's bit is noted or a position is read; compared: positions, or intervals; meet: steps along names in CA13H's store",
             "request | the number | engine | parts | proved | pairs | lower | upper | left | solved | known after | marks | compared | meet"]
    for item in loads():
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(asked))
            proved, steps = within(item, asked, answer)
            size = len(item.family.blocks)
            numbers = ["-"] * 5
            if steps:
                end = steps[-1]
                if end.paid + size != program.functions(ticks, "CA27F.Union")["tuples"]:
                    fail(f"{item.name}, {asked.title()}: the program says {answer}")
                each = replace(asked, parts=(1,) * sum(asked.parts))
                known = next(s.paid for s in seen_after(program.ask([item.family.text(each)], program.path.parent / "steps.tix")[0])[1] if (s.low, s.high) == (end.low, end.high))
                numbers = [str(n) for n in (end.low, end.high, end.left, end.paid, known)]
            tests = program.functions(ticks, "CA32E.Apart")
            lines.append(" | ".join([item.name, str(item.union), asked.title(), str(proved), str(comb(size, 2)), *numbers,
                                     *map(str, [tests["fixed"] + tests["selected'45'marks"], tests["conflict"] + tests["separate"], program.functions(ticks, "CA13H.Store")["meet"]])]))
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
            request = item.family.text(asked)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            within(item, asked, answer)
            plan.append((item.name, asked.title(), [request], [answer]))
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
