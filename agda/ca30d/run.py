#!/usr/bin/env python3
"""Step CA30D: a larger lower limit for the union of many blocks, from pairs and some triples, compiled. What is printed is compared with an
account that lists the rows of each block and knows no classes, and what the program does is counted and timed
(doc/reports/REPORT-CA30D.md).
Run by hand; the study's check covers agda/clients/CA30D and agda/test/refused/CA30D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30d/run.py record'         the same, but write agda/ca30d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30d" / "recorded.txt"
MALFORMED: Final = ("s", "s 1", "s 1 1", "s 1 1 1 1 0 0", "s 1 1 0 1 1 0", "s 1 2 0 1 0 0 0 2 1 0 0", "s 1 2 0 1 0 0 0 1 1 0 0", "s 1 1 0 1 0 1 4 0", "s 1 1 0 1 0 0 0", "q 1 1 0 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30d: {message}")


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


type Parents = tuple[int, ...]
"""A forest over blocks in order: k for the k-th block before it, or 0 for none"""


def edges(parents: Parents) -> list[tuple[int, int]]:
    return [(i, i - k) for i, k in enumerate(parents) if k]


def is_forest(parents: Parents, size: int) -> bool:
    return len(parents) == size and all(0 <= k <= i for i, k in enumerate(parents))


@dataclass(frozen=True)
class Family:
    """The blocks in order, a forest, and for each block a forest over those before it."""
    positions: int
    blocks: tuple[Block, ...]
    forest: Parents
    plan: tuple[Parents, ...]

    def __post_init__(self) -> None:
        if not is_forest(self.forest, len(self.blocks)) or len(self.plan) != len(self.blocks) or not all(is_forest(own, i) for i, own in enumerate(self.plan)):
            raise ValueError("a parent isn't an earlier block")
        if any(len(b.selected) != self.positions for b in self.blocks):
            raise ValueError("the blocks aren't aligned")

    def text(self, engine: str) -> str:
        return " ".join([engine, *map(str, [self.positions, len(self.blocks), *(n for k, own, b in zip(self.forest, self.plan, self.blocks) for n in [k, *own, *b.numbers()])])])


def prefixes(forest: Parents) -> tuple[Parents, ...]:
    return tuple(forest[:i] for i in range(len(forest)))


@dataclass(frozen=True)
class Account:
    """From sets of tuples: the sums, with the triples of the plan and of the parts of the forest, the union, and the conditions of the theorems"""
    singles: int
    edges: int
    pairs: int
    triples: int
    by_parts: int
    union: int
    connected: bool
    linked: bool

    def answer(self, engine: str) -> str:
        match engine:
            case "s": return spaced([self.singles, self.pairs, self.triples])
            case "u": return str(self.singles - self.edges)
            case "l": return str(max(0, self.singles - self.pairs))
            case "c": return str(max(0, self.singles + self.triples - self.pairs))
            case "p": return str(max(0, self.singles + self.by_parts - self.pairs))
            case _: return str(self.union)


type Image[T] = frozenset[T]


def in_one_piece[T](images: Sequence[Image[T]], parents: Parents, row: T) -> bool:
    """The blocks that show the row are connected: by a search along edges"""
    holders = {i for i, image in enumerate(images) if row in image}
    reached, new = set[int](), {min(holders)} if holders else set[int]()
    while new:
        reached |= new
        new = {y for a, b in edges(parents) for x, y in ((a, b), (b, a)) if x in reached and y in holders} - reached
    return reached == holders


def account[T](images: Sequence[Image[T]], forest: Parents, plan: Sequence[Parents]) -> Account:
    union = frozenset[T]().union(*images)

    def triples(plan: Sequence[Parents]) -> int:
        return sum(len(images[a] & images[b] & images[i]) for i, own in enumerate(plan) for a, b in edges(own))

    return Account(sum(map(len, images)), sum(len(images[a] & images[b]) for a, b in edges(forest)), sum(len(a & b) for a, b in combinations(images, 2)),
                   triples(plan), triples(prefixes(forest)), len(union), all(in_one_piece(images, forest, row) for row in union),
                   all(in_one_piece(images[:i], own, row) for i, own in enumerate(plan) for row in images[i]))


def spaced(numbers: Iterable[int]) -> str:
    return " ".join(map(str, numbers))


def small(rng: random.Random) -> Iterator[Family]:
    # All triples of the blocks of two names with at most one condition that show the older name, in a chain
    conditions: list[Fixed | Related] = [Fixed(x, b) for x in range(2) for b in range(2)]
    conditions += [Related(d, x, y) for x in range(2) for y in range(2) for d in (False, True)]
    ones = [Block(2, (1,), ()), *(Block(2, (1,), (c,)) for c in conditions)]
    for a, b, c in product(ones, repeat=3):
        yield Family(1, (a, b, c), (0, 1, 1), prefixes((0, 1, 1)))

    def block(positions: int) -> Block:
        names = rng.randrange(1, 5)

        def condition() -> Fixed | Related:
            x, y = rng.randrange(names), rng.randrange(names)
            return Fixed(x, rng.randrange(2)) if rng.random() < .5 else Related(rng.random() < .5, x, y)

        return Block(names, tuple(rng.randrange(names) for _ in range(positions)), tuple(condition() for _ in range(rng.randrange(5))))

    def forest(size: int) -> Parents:
        return tuple(rng.randrange(i + 1) if rng.random() < .3 else min(i, 1) for i in range(size))

    for n in range(5000):
        positions, size = rng.randrange(5), rng.randrange(7)
        whole = forest(size)
        yield Family(positions, tuple(block(positions) for _ in range(size)), whole, prefixes(whole) if n % 2 else tuple(forest(i) for i in range(size)))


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
    for part in ("src", "clients", "ca30d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca30d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca30d" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def four_images() -> tuple[int, int, int]:
    """All families of four images of four things, with a path: how often the corrected limit is larger than the one from pairs, and the number"""
    images = [frozenset(k for k in range(4) if bits >> k & 1) for bits in range(16)]
    accounts = [account(family, (0, 1, 1, 1), prefixes((0, 1, 1, 1))) for family in product(images, repeat=4)]
    for a in accounts:
        checked("four images", a, True)
    return len(accounts), sum(a.by_parts > 0 for a in accounts), sum(a.linked for a in accounts)


def checked(name: str, a: Account, parts: bool) -> None:
    upper, room = a.singles - a.edges, a.union + a.pairs
    if (a.singles + a.triples > room or a.singles + a.by_parts > room or (a.singles + a.triples == room) != a.linked
            or ((a.answer("p") == str(upper)) != a.connected) or (a.connected and parts and not a.linked)):
        fail(f"{name}: the account disagrees with a theorem: {a}")


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(30)))
    accounts = [account([b.tuples() for b in family.blocks], family.forest, family.plan) for family in asked]
    seen = Counter[str]()
    for family, a in zip(asked, accounts, strict=True):
        parts = family.plan == prefixes(family.forest)
        checked(str(family), a, parts)
        lower, better = int(a.answer("l")), int(a.answer("c"))
        seen["  with the parts of one forest"] += parts
        seen["  with forests that aren't its parts"] += not parts
        seen["  the corrected limit is larger than the one from pairs"] += better > lower
        seen["  the limit from pairs is the number"] += lower == a.union
        seen["  the corrected limit is the number"] += better == a.union
        seen["  the corrected limit is the number, and the upper one isn't"] += better == a.union != a.singles - a.edges
        seen["  the corrected limit with the parts of the forest meets the upper one"] += a.connected
        seen["  both limits differ from the number"] += better != a.union != a.singles - a.edges
    every = program.path.parent / "all.tix"
    for engine in "sulcpe":
        for family, a, got in zip(asked, accounts, program.ask([family.text(engine) for family in asked], every), strict=True):
            if got != a.answer(engine):
                fail(f"{family.text(engine)}: the program prints {got}; expected {a.answer(engine)}")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail("the cases are too weak")
    fours, larger, exact = four_images()
    return [f"compared: {len(asked)} families of blocks: the sums, the upper limit, the lower limit from pairs, both corrected ones, and the number from all choices",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"refused: {len(MALFORMED)} malformed requests",
            f"in the account alone, all {fours} families of four images of four things with a path: triples add something in {larger}, and give the number in {exact}"]


@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    family: Family
    account: Account


def below(back: int, size: int) -> Parents:
    """Each block below the one that comes so many places before it"""
    return tuple(back if i >= back else 0 for i in range(size))


def with_parts(positions: int, blocks: list[Block], forest: Parents) -> Family:
    return Family(positions, tuple(blocks), forest, prefixes(forest))


def path(size: int) -> Family:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return with_parts(width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)], below(1, size))


def tied(i: int) -> tuple[Fixed | Related, ...]:
    """8 names are shown and 8 hidden. Each block ties its hidden names to the shown ones in its own way, and the images are the same."""
    return tuple(Related(bool(i >> x & 1), x, x + 8) for x in range(8))


def same(size: int) -> Family:
    return with_parts(8, [Block(16, tuple(range(8, 16)), tied(i)) for i in range(size)], below(1, size))


def in_turn(size: int, back: int) -> Family:
    """The same, but two halves of the image take turns."""
    return with_parts(8, [Block(16, tuple(range(8, 16)), (*tied(i), Fixed(15, i % 2))) for i in range(size)], below(back, size))


def loads() -> Iterator[Load]:
    for size in (3, 6, 10, 20, 40):
        engines = "ulpe" if size <= 10 else "ulp"
        next_to, pairs, triples = size - 1, comb(size, 2), comb(size - 1, 2)
        one, other = (size + 1) // 2, size // 2
        half_pairs, half_triples = comb(one, 2) + comb(other, 2), comb(one - 1, 2) + comb(other - 1, 2)
        # The numbers are worked out by hand, not from rows.
        yield Load(f"{size} blocks in a path", engines, path(size), Account(32 * size, 16 * next_to, 16 * next_to, 0, 0, 16 * (size + 1), True, True))
        yield Load(f"{size} blocks with the same image", engines, same(size), Account(256 * size, 256 * next_to, 256 * pairs, 256 * triples, 256 * triples, 256, True, True))
        yield Load(f"{size} blocks, two images in turn, each below the last", engines, in_turn(size, 1), Account(128 * size, 0, 128 * half_pairs, 0, 0, 256, False, size < 4))
        yield Load(f"{size} blocks, two images in turn, each below its like", engines, in_turn(size, 2),
                   Account(128 * size, 128 * (size - 2), 128 * half_pairs, 128 * half_triples, 128 * half_triples, 256, True, True))


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Asked for: u the upper limit from the forest, l the lower limit from all pairs, p the same with the triples of the",
             "forest's parts, e the exact number from all choices. solves: blocks and joint blocks counted; tell and meet: conditions told to CA13H's",
             "store, and its steps along names; classes: steps of CA24K's count",
             "request | engine | answer | solves | tell | meet | classes"]
    for item in loads():
        size = len(item.family.blocks)
        pairs = comb(size, 2)
        solves = {"u": size + len(edges(item.family.forest)), "l": size + pairs, "p": size + pairs + sum(len(edges(own)) for own in item.family.plan), "e": 2 ** size - 1}
        for engine in item.engines:
            answer, ticks = program.work(item.family.text(engine))
            if answer != item.account.answer(engine):
                fail(f"{item.name}, {engine}: {answer}; expected {item.account.answer(engine)}")
            solved = program.functions(ticks, "CA27F.Union")["tuples"]
            if solved != solves[engine]:
                fail(f"{item.name}, {engine}: {solved} solves; expected {solves[engine]}")
            store = program.functions(ticks, "CA13H.Store")
            cells = (solved, store["tell"], store["meet"], program.functions(ticks, "CA24K.Classes")["classes"])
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
