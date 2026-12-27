#!/usr/bin/env python3
"""Step CA30E: the best forest for the upper limit of a union of many blocks, compiled. What is printed is compared with an
account that lists the rows of each block and tries all forests, and what the program does is counted and timed
(doc/reports/REPORT-CA30E.md).
Run by hand; the study's check covers agda/clients/CA30E and agda/test/refused/CA30E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30e/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30e/run.py record'         the same, but write agda/ca30e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30e/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca30e" / "recorded.txt"
MALFORMED: Final = ("b", "b 1", "b 0 1", "b 0 1 1 1 1 0 0", "q 0 1 1 0 1 0 0", "o 2", "o 2 1 0", "o 2 1 0 2", "o 2 1 0 1 1")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30e: {message}")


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

    def text(self, engine: str, allowed: int | None = None) -> str:
        """All pairs may be solved, unless a number is given."""
        return " ".join([engine, *map(str, [comb(len(self.blocks), 2) if allowed is None else allowed, self.positions, len(self.blocks), *(n for k, b in zip(self.parents, self.blocks) for n in [k, *b.numbers()])])])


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
    """From sets of tuples: the number of each block and of each pair, the union, and the weight of the heaviest forest"""
    numbers: tuple[int, ...]
    pairs: dict[tuple[int, int], int]
    union: int
    best: int

    def weight(self, edges: Iterable[tuple[int, int]]) -> int:
        return sum(self.pairs[min(a, b), max(a, b)] for a, b in edges)


def account(family: Family) -> Account:
    images = [b.tuples() for b in family.blocks]
    pairs = {(a, b): len(images[a] & images[b]) for a, b in combinations(range(len(images)), 2)}
    return Account(tuple(map(len, images)), pairs, len(frozenset[Row]().union(*images)), max(sum(pairs[e] for e in edges) for edges in forests(len(images))))


def star(size: int) -> Forest:
    return tuple((0, i) for i in range(1, size))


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

    for _ in range(4000):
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
    for part in ("src", "clients", "ca30e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca30e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca30e" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def edges_of(size: int, numbers: list[int]) -> Forest:
    """The edges of a printed plan, if each block is placed once and each parent before its children. The program's names count
    from the newest block."""
    placed, edges = list[int](), list[tuple[int, int]]()
    for name, parent in zip(numbers[::2], numbers[1::2], strict=True):
        if name in placed or name >= size or parent not in (*placed, name):
            fail(f"no plan: {numbers}")
        placed.append(name)
        if parent != name:
            edges.append((size - 1 - parent, size - 1 - name))
    if len(placed) != size:
        fail(f"a block is missing: {numbers}")
    return tuple(edges)


def compared(program: Program) -> list[str]:
    rng = random.Random(30)
    asked = list(small(random.Random(29)))
    accounts = [account(family) for family in asked]
    every = program.path.parent / "all.tix"
    seen = Counter[str]()

    def printed(engine: str, allowed: list[int | None]) -> list[list[int]]:
        return [[int(n) for n in line.split()] for line in program.ask([f.text(engine, k) for f, k in zip(asked, allowed, strict=True)], every)]

    everything: list[int | None] = [None] * len(asked)
    few: list[int | None] = [rng.randrange(comb(len(f.blocks), 2) + 1) for f in asked]
    answers = {engine: printed(engine, everything) for engine in "bpfus"}
    short, short_plans = printed("b", few), printed("p", few)
    for i, (family, a) in enumerate(zip(asked, accounts, strict=True)):
        total, size = sum(a.numbers), len(family.blocks)
        want = {"b": [total - a.best, a.best, 1], "f": [total - a.best, a.best, 1], "u": [total - a.weight(family.edges())], "s": [total - a.weight(star(size))]}
        for engine, numbers in want.items():
            if answers[engine][i] != numbers:
                fail(f"{family.text(engine)}: the program prints {answers[engine][i]}; expected {numbers}")
        if a.weight(edges_of(size, answers["p"][i])) != a.best:
            fail(f"{family.text('p')}: this forest isn't the heaviest: {answers['p'][i]}")
        limit, weight, tested = short[i]
        if limit != total - weight or a.weight(edges_of(size, short_plans[i])) != weight or limit < a.union or (tested and weight != a.best):
            fail(f"{family.text('b', few[i])}: {short[i]}, {short_plans[i]}; the heaviest forest weighs {a.best}")
        seen["families"] += 1
        seen["  the best forest is better than the star with the first block"] += a.weight(star(size)) < a.best
        seen["  no forest in the order given is as good"] += max(a.weight((p, i) for i, p in enumerate(ps, 1) if p < i) for ps in product(*(range(i + 1) for i in range(1, size)))) < a.best
        seen["  the best limit is the number"] += total - a.best == a.union
        seen["  the best forest has no edge, with two blocks or more"] += a.best == 0 and size > 1
        seen["  with too few pairs, and the limit isn't the lowest"] += weight != a.best
        seen["  with too few pairs, the limit is the lowest, and the test doesn't say so"] += weight == a.best and not tested
    # Edges given in any order and direction
    given = [(size, edges) for size in range(7) for edges in forests(size)]
    rings = [(size, edges) for size in range(3, 6) for k in range(3, size + 1) for edges in combinations(list(combinations(range(size), 2)), k) if joined(size, edges) is None]
    requests = list[str]()
    for size, edges in given + rings:
        turned = [(b, a) if rng.random() < .5 else (a, b) for a, b in rng.sample(edges, len(edges))]
        requests.append(" ".join(map(str, ["o", size, len(edges), *(size - 1 - x for e in turned for x in e)])))
    for (size, edges), line in zip(given + rings, program.ask(requests, every), strict=True):
        if joined(size, edges) is None:
            if line != "cycle":
                fail(f"{edges} closes a cycle, and the program prints {line}")
        elif {frozenset(e) for e in edges_of(size, [int(n) for n in line.split()])} != {frozenset(e) for e in edges}:
            fail(f"{edges} is put into order as {line}")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} families of up to 6 blocks, each with all forests over them: the limit, the forest, and the test, with all pairs allowed and with fewer",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"put into order: all {len(given)} forests of up to 6 blocks, as edges in any order and direction; {len(rings)} sets of edges with a cycle are refused",
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The numbers are worked out by hand, not from rows: all single blocks, the heaviest forest, and the star with the first block."""
    name: str
    family: Family
    singles: int
    best: int
    star: int

    def answer(self, engine: str) -> str:
        return str(self.singles - self.star) if engine == "s" else f"{self.singles - self.best} {self.best} 1"


def in_a_star(positions: int, blocks: list[Block]) -> Family:
    return Family(positions, tuple(blocks), tuple(range(len(blocks))))


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def path(size: int) -> Family:
    return in_a_star(*steps(size))


def hub(size: int) -> Family:
    """Blocks that show one count each, and have nothing in common. The last block shows everything."""
    width = size + 4
    return in_a_star(width, [*(Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size))) for i in range(size - 1)), Block(width, tuple(range(width)), ())])


def same(size: int) -> Family:
    """8 names are shown and 8 hidden. Each block ties its hidden names to the shown ones in its own way, and the images are the same."""
    return in_a_star(8, [Block(16, tuple(range(8, 16)), tuple(Related(bool(i >> x & 1), x, x + 8) for x in range(8))) for i in range(size)])


def loads() -> Iterator[Load]:
    for size in (3, 6, 10, 20, 40):
        yield Load(f"{size} blocks in a path", path(size), 32 * size, 16 * (size - 1), 16)
        yield Load(f"{size} blocks, the last holds the others", hub(size), 16 * (size - 1) + 2 ** (size + 4), 16 * (size - 1), 16)
        yield Load(f"{size} blocks with the same image", same(size), 256 * size, 256 * (size - 1), 256 * (size - 1))


ENGINES: Final = "sbf"


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Asked for: s the star with the first block (CA29D's limit), b the best forest, f the same with every pair solved first",
             "pairs: solved, without the single blocks; tell and meet: conditions told to CA13H's store, and its steps along names;",
             "looked at: edges looked at to find the next one",
             "request | engine | limit | taken off | pairs | tell | meet | looked at"]
    for item in loads():
        size = len(item.family.blocks)
        for engine in ENGINES:
            answer, ticks = program.work(item.family.text(engine))
            if answer != item.answer(engine):
                fail(f"{item.name}, {engine}: {answer}; expected {item.answer(engine)}")
            solved = program.functions(ticks, "CA27F.Union")["tuples"] - size
            if engine != "b" and solved != {"s": size - 1, "f": comb(size, 2)}[engine] or solved > comb(size, 2):
                fail(f"{item.name}, {engine}: {solved} pairs are solved")
            store = program.functions(ticks, "CA13H.Store")
            limit = int(answer.split()[0])
            lines.append(" | ".join([item.name, engine, *map(str, (limit, item.singles - limit, solved, store["tell"], store["meet"], program.functions(ticks, "CA30E.Grow")["next"]))]))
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
        for engine in ENGINES:
            plan.append((item.name, engine, [item.family.text(engine)], [item.answer(engine)]))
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
