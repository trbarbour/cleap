#!/usr/bin/env python3
"""Step CA22F: are the successful rows in order, compiled. What is printed is compared with an account that lists the assignments,
sorts them by their own paths and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA22F.md). Run by hand; the study's check covers agda/clients/CA22F and agda/test/refused/CA22F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22f/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22f/run.py record'         the same, but write agda/ca22f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22f/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca22f" / "recorded.txt"
MALFORMED: Final = ("o", "o 0 1", "o 1 1 0", "o 1 1 0 0", "o 1 2 0 0 0 7", "o 1 1 0 1 0 0 7", "o 1 1 0 0 2 0 0 7", "o 1 1 0 0 0 7 0", "o 1 1 0 0 0", "c 1 1 0 0 0 7")

type Fate = Literal["won", "lost", "halted"]
YES: Final = "in order"
NO: Final = "out of order"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22f: {message}")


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
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and then all are sorted by the bits that their paths paid
# for. Rows of the same path keep the table's order. It knows no blocks and no sizes.

@dataclass(frozen=True)
class Followed:
    fate: Fate
    value: int | None
    route: tuple[tuple[int, int], ...]


def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Followed:
    route: dict[int, int] = {}
    while isinstance(t, Draw):
        if t.key not in given and t.key not in route:
            if len(route) == fuel:
                return Followed("halted", None, tuple(route.items()))
            route[t.key] = value[t.key]
        t = t.right if value[t.key] else t.left
    return Followed("lost" if t.value is None else "won", t.value, tuple(route.items()))


@dataclass(frozen=True)
class Listed:
    row: tuple[int, ...]
    end: Followed


def table(q: Query) -> list[Listed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            listed.append(Listed(row, followed(q.tree, given | value, given, q.fuel)))
    return listed


def by_path(rows: list[Listed]) -> list[Listed]:
    return sorted(rows, key=lambda r: tuple(b for _, b in r.end.route))


def covered(t: Tree, known: frozenset[int]) -> bool:
    return isinstance(t, Leaf) or (t.key in known and covered(t.left, known) and covered(t.right, known))


def small(rng: random.Random) -> Iterator[Query]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.choice((None, None, 7, 7, 8)))
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(120):
        t = tree(4)
        for keys, given in product(words, presets):
            # The latest decision on a key comes first, and the first one counts.
            settled = tuple(dict(reversed(given)).items())
            if covered(t, frozenset(keys) | {k for k, _ in given}):
                yield from (Query(fuel, keys, settled, t) for fuel in range(5))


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
    for part in ("src", "clients", "ca22f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca22f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca22f" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(22)))
    want: list[str] = []
    seen = Counter[str]()
    for q in asked:
        rows = by_path(table(q))
        won = [r.row for r in rows if r.end.fate == "won"]
        want.append(YES if won == sorted(won) else NO)
        seen["out of order"] += want[-1] == NO
        seen["in order, but the list with the failed and halted rows isn't"] += want[-1] == YES and [r.row for r in rows] != sorted(r.row for r in rows)
        seen["without a success"] += not won
        values = [r.end.value or 0 for r in rows if r.end.fate == "won"]
        seen["the results are in order and the rows aren't"] += want[-1] == NO and values == sorted(values)
        seen["the rows are in order and the results aren't"] += want[-1] == YES and values != sorted(values)
    every = program.path.parent / "all.tix"

    def answers(engine: str) -> list[str]:
        return program.ask([q.text(engine) for q in asked], every)

    for engine in "ol":
        for q, got, expected in zip(asked, answers(engine), want, strict=True):
            if got != expected:
                fail(f"{q.text(engine)}: the program prints {got}; expected {expected}")
    wrong = {engine: sum(got != expected for got, expected in zip(answers(engine), want, strict=True)) for engine in "nf"}
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(wrong.values()) or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} requests, by first and last rows and by the list",
            *(f"  {name}: {amount}" for name, amount in seen.items()),
            f"noticed: comparing only ends side by side, at {wrong['n']} requests, and only first rows, at {wrong['f']}",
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
    ends: int                                       # with a success
    want: str


LISTED: Final = 14


def loads() -> Iterator[Load]:
    def load(name: str, width: int, keys: tuple[int, ...], tree: Tree, ends: int, want: str) -> Load:
        return Load(name, Query(len(keys), tuple(range(width)), (), tree), ends, want)

    for width, teeth in ((14, 2), (14, 8), (64, 16), (256, 16)):
        first = tuple(range(teeth))
        yield load(f"{width} keys, the first {teeth} drawn in a row", width, first, comb(first), teeth, YES)
    for width, depth in ((14, 8), (64, 8)):
        first, late = tuple(range(depth)), tuple(range(width - depth, width))
        yield load(f"{width} keys, the first {depth} drawn in a full tree", width, first, full(first), 2 ** depth, YES)
        yield load(f"{width} keys, the last {depth} drawn in a full tree", width, late, full(late), 2 ** depth, NO)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: rows made as first or last ones (edge, one for each position), pairs compared and positions",
             "looked at (less?), and all functions of the solver that lists completions (CA15A.Solve, CA13H.Enumerate); for the list its",
             "positions looked at and the same solver",
             "request | successful ends | test: positions made | looked at | solver | list: positions looked at | solver"]
    for load in loads():
        cells: list[str] = []
        for engine in "ol" if len(load.query.keys) <= LISTED else "o":
            answer, text = program.work(load.query.text(engine))
            if answer != load.want:
                fail(f"{load.name}: {answer}; expected {load.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            own = program.functions(text, "CA22F.Span")
            if engine == "o":
                if solver:
                    fail(f"{load.name}: the solver is entered {solver} times")
                cells.append(str(own["edge"]))
            cells += [str(own["less'63'"]), str(solver)]
        lines.append(" | ".join([load.name, str(load.ends), *cells, *([] if len(load.query.keys) <= LISTED else ["not run"])]))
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
    # The test is asked for `REPEATS` times in one process, the list once.
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for load in loads():
        for engine in "ol" if len(load.query.keys) <= LISTED else "o":
            times = REPEATS if engine == "o" else 1
            plan.append((load.name, engine, [load.query.text(engine)] * times, [load.want] * times))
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
