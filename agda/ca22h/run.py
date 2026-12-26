#!/usr/bin/env python3
"""Step CA22H: the number of open requested keys, compiled. What is printed is compared with an account that walks the tree with
a set of names and shares no code with it, and what the program does is counted and timed (doc/reports/REPORT-CA22H.md). Run by
hand; the study's check covers agda/clients/CA22H and agda/test/refused/CA22H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22h/run.py record'         the same, but write agda/ca22h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca22h" / "recorded.txt"
MALFORMED: Final = ("u", "u 0 1", "u 0 1 1 0", "u 0 1 1 0 0", "u 0 1 2 0 0 0 7", "u 0 1 1 0 1 0 0 7", "u 0 1 1 0 0 2 0 0 7", "u 0 1 1 0 0 0 7 0", "u 0 1 1 0 0 0", "c 0 1 1 0 0 0 7")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22h: {message}")


@dataclass(frozen=True)
class Leaf:
    value: int | None


@dataclass(frozen=True)
class Draw:
    key: int
    left: "Tree"
    right: "Tree"


type Tree = Leaf | Draw


def written(t: Tree) -> list[int]:
    match t:
        case Leaf(value):
            return [1] if value is None else [0, value]
        case Draw(key, left, right):
            return [2, key, *written(left), *written(right)]


@dataclass(frozen=True)
class Query:
    """`shared` digits begin every key, and the key's number in base two follows."""
    shared: int
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.shared, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: a set of names, made anew at each end of a path.

def ended(q: Query) -> list[str]:
    found: list[str] = []

    def walk(t: Tree, known: Mapping[int, int], fuel: int) -> None:
        match t:
            case Leaf(value):
                stop(known, "l" if value is None else f"w{value}")
            case Draw(key, left, right) if key in known:
                walk(right if known[key] else left, known, fuel)
            case Draw() if fuel == 0:
                stop(known, "h")
            case Draw(key, left, right):
                walk(left, {**known, key: 0}, fuel - 1)
                walk(right, {**known, key: 1}, fuel - 1)

    def stop(known: Mapping[int, int], kind: str) -> None:
        found.append(f" {kind}:{len(set(q.keys) - set(known))}")

    walk(q.tree, dict(reversed(q.given)), q.fuel)
    return found


@dataclass(frozen=True)
class Shape:
    query: Query
    repeats: bool
    preset: bool
    unasked: bool


def drawn(t: Tree) -> frozenset[int]:
    return frozenset() if isinstance(t, Leaf) else frozenset((t.key,)) | drawn(t.left) | drawn(t.right)


def small(rng: random.Random) -> Iterator[Shape]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.choice((None, None, 7, 7, 8)))
        return Draw(rng.randrange(6), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (5, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(120):
        t = tree(4)
        for keys, given in product(words, presets):
            shape = (len(set(keys)) < len(keys), any(k in keys for k, _ in given), not drawn(t) <= set(keys))
            yield from (Shape(Query(rng.choice((0, 3)), fuel, keys, given, t), *shape) for fuel in range(5))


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
    for part in ("src", "clients", "ca22h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca22h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca22h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(22)))
    want = ["".join(ended(shape.query)) for shape in asked]
    every = program.path.parent / "all.tix"
    for engine in "ur":
        for shape, got, expected in zip(asked, program.ask([shape.query.text(engine) for shape in asked], every), want, strict=True):
            if got != expected:
                fail(f"{shape.query.text(engine)}: the program prints {got}; expected {expected}")
    leaks = sum(got != expected for got, expected in zip(program.ask([shape.query.text("x") for shape in asked], every), want, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = {"with a repeated key": sum(s.repeats for s in asked), "with a requested key decided before": sum(s.preset for s in asked),
            "with a draw of a key that isn't requested": sum(s.unasked for s in asked), "with a halted path": sum(" h:" in w for w in want)}
    if not leaks or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} requests, {sum(w.count(':') for w in want)} ends of paths, by the index and by recounting",
            *(f"  {name}: {amount}" for name, amount in seen.items()),
            f"noticed: one index for both sides, at {leaks} requests",
            f"refused: {len(MALFORMED)} malformed requests"]


# A comb draws its keys one after the other, and each succeeds at once if it is false. A full tree has all combinations.
def comb(keys: tuple[int, ...]) -> Tree:
    tree: Tree = Leaf(None)
    for key in reversed(keys):
        tree = Draw(key, Leaf(7), tree)
    return tree


def full(keys: tuple[int, ...]) -> Tree:
    if not keys:
        return Leaf(7)
    below = full(keys[1:])
    return Draw(keys[0], below, below)


@dataclass(frozen=True)
class Load:
    name: str
    query: Query


def loads() -> Iterator[Load]:
    def load(name: str, keys: tuple[int, ...], tree: Tree, fuel: int, shared: int = 0) -> Load:
        return Load(name, Query(shared, fuel, keys, (), tree))

    some = tuple(range(4))
    yield load("4 keys, 2 drawn in a row", some, comb(some[:2]), 2)
    yield load("16 keys, none drawn", tuple(range(16)), Leaf(7), 0)
    yield load("16 keys, 8 drawn in a row", tuple(range(16)), comb(tuple(range(8))), 8)
    yield load("256 keys, none drawn", tuple(range(256)), Leaf(7), 0)
    yield load("256 keys, 16 drawn in a row", tuple(range(256)), comb(tuple(range(0, 256, 16))), 16)
    yield load("256 positions of 4 keys, 4 drawn in a row", some * 64, comb(some), 4)
    yield load("64 keys, 16 others drawn in a row", tuple(range(64)), comb(tuple(range(64, 80))), 16)
    yield load("64 keys, 8 drawn in a full tree", tuple(range(64)), full(tuple(range(0, 64, 8))), 8)
    yield load("64 keys after 256 shared digits, 8 drawn in a row", tuple(range(64)), comb(tuple(range(0, 64, 8))), 8, 256)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps along keys in the index (put, fresh), digits compared (sameID, the tree's own look-ups of",
             "decisions included), and steps over requested keys in the recount (open-keys)",
             "request | ends | index: steps | digits | recount: digits | open-keys"]
    for load in loads():
        want = ended(load.query)
        cells: list[str] = []
        for engine in "ur":
            answer, text = program.work(load.query.text(engine))
            if answer != "".join(want):
                fail(f"{load.name}: another answer")
            index, word = program.functions(text, "CA22H.Index"), program.functions(text, "CA18D.Word")
            digits = program.functions(text, "Kics.Runtime")["sameID"]
            steps, recount = index["put"] + index["fresh"], word["open'45'keys"]
            if (recount if engine == "u" else steps) != 0:
                fail(f"{load.name}: {engine} does the other's work")
            cells += [str(steps), str(digits)] if engine == "u" else [str(digits), str(recount)]
        lines.append(" | ".join([load.name, str(len(want)), *cells]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"
REPEATS: Final = 20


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
    for load in loads():
        plan += [(load.name, engine, [load.query.text(engine)] * REPEATS, ["".join(ended(load.query))] * REPEATS) for engine in "ur"]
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
