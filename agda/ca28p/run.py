#!/usr/bin/env python3
"""Step CA28P: the union of three blocks' tuples, compiled. What is printed is compared with an account that lists the rows of
each block and knows no classes, and what the program does is counted and timed (doc/reports/REPORT-CA28P.md).
Run by hand; the study's check covers agda/clients/CA28P and agda/test/refused/CA28P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28p/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28p/run.py record'         the same, but write agda/ca28p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28p/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28p" / "recorded.txt"
MALFORMED: Final = ("u", "u 1", "u 1 1 0 0 1 0 0", "u 1 1 1 0 1 0 0 1 0 0", "u 1 1 0 1 4 0 1 0 0 1 0 0", "u 1 1 0 1 2 0 1 0 0 1 0 0 1 0 0", "u 1 1 0 0 1 0 0 1 0 0 0", "q 1 1 0 0 1 0 0 1 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28p: {message}")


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
    for part in ("src", "clients", "ca28p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca28p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca28p" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(28)))
    wanted: dict[str, list[str]] = {engine: [] for engine in "ue123t"}
    without: list[str] = []
    least: list[str] = []
    seen = Counter[str]()
    for blocks in asked:
        a, b, c = (block.tuples() for block in blocks)
        numbers = [len(s) for s in (a, b, c, a & b, a & c, b & c, a & b & c, a | b | c)]
        wanted["u"].append(spaced(numbers))
        for engine, n in (("1", numbers[0]), ("2", numbers[3]), ("3", numbers[6]), ("t", numbers[7])):
            wanted[engine].append(str(n))
        j = len(blocks[0].selected)
        names, says = [x.names for x in blocks], [len(x.says) for x in blocks]
        wanted["e"].append(spaced([names[0], says[0], sum(names[:2]), j + sum(says[:2]), sum(names), 2 * j + sum(says)]))
        without.append(str(max(0, sum(numbers[:3]) - sum(numbers[3:6]))))
        least.append(str(min(numbers[3:6])))
        seen["triples"] += 1
        seen["  with the same image, of more than one tuple"] += a == b == c and len(a) > 1
        seen["  whose pairs all share a tuple, and the three don't"] += min(numbers[3:6]) > 0 and not numbers[6]
        seen["  where all three share a tuple"] += numbers[6] > 0
        seen["  with an empty block beside one that isn't"] += min(numbers[:3]) == 0 < max(numbers[:3])
        seen["  with a name selected twice"] += any(len(set(x.selected)) < j for x in blocks)
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([text(engine, blocks) for blocks in asked], every)

    for engine, want in wanted.items():
        for blocks, got, expected in zip(asked, ask(engine), want, strict=True):
            if got != expected:
                fail(f"{text(engine, blocks)}: the program prints {got}; expected {expected}")
    if ask("x") != without or ask("y") != least:
        fail("a wrong account isn't wrong in the way that it says")
    no_triple = sum(x != y for x, y in zip(without, wanted["t"], strict=True))
    guessed = sum(x != y for x, y in zip(least, wanted["3"], strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not no_triple or not guessed or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} triples of blocks: the seven numbers and the union, the sizes of the joint blocks, and the union from all rows",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the triple left out, in {no_triple} triples; the triple guessed from the pairs, in {guessed}",
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    blocks: Three
    wants: Mapping[str, str]


def with_answers(name: str, engines: str, blocks: Three, numbers: tuple[int, int, int, int]) -> Load:
    """From how many tuples each block, each pair and the triple show, and the union"""
    one, two, three, union = numbers
    return Load(name, engines, blocks, {"u": spaced([one] * 3 + [two] * 3 + [three, union]), "1": str(one), "2": str(two), "3": str(three), "t": str(union)})


def fixed(width: int) -> Three:
    """All names are shown, and each block fixes another one."""
    def one(name: int) -> Block:
        return Block(width, tuple(range(width)), (Fixed(name, 1),))
    return one(0), one(1), one(2)


def hidden(width: int) -> Three:
    """The older half is shown, and each hidden name is the same as a shown one, or different, or free. The images are the same."""
    half = width // 2

    def one(says: tuple[Related, ...]) -> Block:
        return Block(width, tuple(range(half, width)), says)
    return one(tuple(Related(False, x, x + half) for x in range(half))), one(tuple(Related(True, x, x + half) for x in range(half))), one(())


def loads() -> Iterator[Load]:
    for width in (4, 8, 16, 32, 64):
        engines = "u123t" if width <= 8 else "u123"
        yield with_answers(f"{width} names each, all shown, another one fixed in each block", engines, fixed(width), (2 ** (width - 1), 2 ** (width - 2), 2 ** (width - 3), 7 * 2 ** (width - 3)))
        yield with_answers(f"{width} names each, half shown, the same image", engines, hidden(width), (2 ** (width // 2),) * 4)


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Asked for: u all seven numbers and the union, 1 the first block's number, 2 the first pair's, 3 the triple's, t the",
             "union from all rows. names and conditions: of what is solved in all; tell and meet: conditions told to CA13H's store, and its steps along names;",
             "classes: steps of CA24K's count; look: names looked up in rows",
             "request | engine | names | conditions | tell | meet | classes | look"]
    for item in loads():
        a, b, c = item.blocks
        j = len(a.selected)
        solved = {"1": ([a.names], [len(a.says)]), "2": ([a.names + b.names], [j + len(a.says) + len(b.says)]), "3": ([a.names + b.names + c.names], [2 * j + len(a.says) + len(b.says) + len(c.says)])}
        pairs = [(a, b), (a, c), (b, c)]
        solved["u"] = [x.names for x in item.blocks] + [x.names + y.names for x, y in pairs] + solved["3"][0], [len(x.says) for x in item.blocks] + [j + len(x.says) + len(y.says) for x, y in pairs] + solved["3"][1]
        solved["t"] = [], []
        for engine in item.engines:
            answer, ticks = program.work(text(engine, item.blocks))
            if answer != item.wants[engine]:
                fail(f"{item.name}, {engine}: {answer}; expected {item.wants[engine]}")
            store = program.functions(ticks, "CA13H.Store")
            names, says = solved[engine]
            cells = (sum(names), sum(says), store["tell"], store["meet"], program.functions(ticks, "CA24K.Classes")["classes"], program.functions(ticks, "CA13H.Language")["look"])
            lines.append(" | ".join([item.name, engine, *map(str, cells)]))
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
            plan.append((item.name, engine, [text(engine, item.blocks)], [item.wants[engine]]))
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
