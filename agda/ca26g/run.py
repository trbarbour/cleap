#!/usr/bin/env python3
"""Step CA26G: the rows that are newly settled with more fuel, compiled. What is printed is compared with an account that lists
the assignments, follows each one twice and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA26G.md).
Run by hand; the study's check covers agda/clients/CA26G and agda/test/refused/CA26G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26g/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26g/run.py record'         the same, but write agda/ca26g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26g/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca26g" / "recorded.txt"
MALFORMED: Final = ("u", "u 0 1", "u 0 1 1 0", "u 0 1 1 0 0", "u 0 1 2 0 0 0 7", "u 0 1 1 0 1 0 0 7", "u 0 1 1 0 0 2 0 0 7", "u 0 1 1 0 0 0 7 0", "q 0 1 1 0 0 0 7", "u 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26g: {message}")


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
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str, fuel: int, more: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [fuel, more, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, with both amounts of fuel. It keeps nothing between them.

@dataclass(frozen=True)
class Followed:
    fate: Fate
    value: int | None
    route: tuple[tuple[int, int], ...]

    def text(self) -> str:
        end = f"won={self.value}" if self.fate == "won" else self.fate
        return " ".join([end, *(f"{k}:{b}" for k, b in self.route)])


def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Followed:
    route: dict[int, int] = {}
    while isinstance(t, Draw):
        if t.key not in given and t.key not in route:
            if len(route) == fuel:
                return Followed("halted", None, tuple(route.items()))
            route[t.key] = value[t.key]
        t = t.right if value[t.key] else t.left
    return Followed("lost" if t.value is None else "won", t.value, tuple(route.items()))


def shown(rows: list[str]) -> str:
    return "".join(f"{row};" for row in rows)


def table(q: Query, fuel: int) -> list[Followed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Followed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            listed.append(followed(q.tree, given | value, given, fuel))
    return listed


@dataclass(frozen=True)
class Change:
    number: int
    end: Followed

    def text(self) -> str:
        return f"{self.number} {self.end.text()}"


def changed(old: list[Followed], new: list[Followed], *, settled: bool) -> list[Change]:
    """The halted rows that are settled now, or that aren't, in the order of the request"""
    return [Change(k, b) for k, (a, b) in enumerate(zip(old, new, strict=True)) if a.fate == "halted" and (b.fate != "halted") == settled]


def by_path(changes: list[Change]) -> list[Change]:
    return sorted(changes, key=lambda c: tuple(b for _, b in c.end.route))


def texts(changes: list[Change]) -> str:
    return shown([c.text() for c in changes])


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
                yield Query(keys, settled, t)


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
    for part in ("src", "clients", "ca26g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca26g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca26g" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, int]] = []
    wanted: dict[str, list[str]] = {engine: [] for engine in "ultp"}
    stepped: dict[str, list[str]] = {engine: [] for engine in "sb"}
    seen = Counter[str]()
    queries = list(small(random.Random(22)))
    for q in queries:
        tables = [table(q, fuel) for fuel in range(7)]
        seen["queries"] += 1
        for fuel, more in product(range(4), range(4)):
            old, new = tables[fuel], tables[fuel + more]
            settled, longer = changed(old, new, settled=True), changed(old, new, settled=False)
            asked.append((q, fuel, more))
            wanted["u"].append(texts(by_path(settled)))
            wanted["l"].append(texts(by_path(longer)))
            wanted["t"].append(texts(settled))
            wanted["p"].append(shown([e.text() for e in new]))
            seen["pairs of fuel"] += 1
            seen["  with updates"] += bool(settled)
            seen["  with updates, and rows that are halted again"] += bool(settled) and bool(longer)
            seen["  with halted rows and new units, but no update"] += more > 0 and bool(longer) and not settled
            seen["  with updates in another order than the request's"] += by_path(settled) != settled
            seen["  with one winner among the updates"] += sum(c.end.fate == "won" for c in settled) == 1
        steps = [changed(tables[f], tables[f + 1], settled=True) for f in range(5)]
        stepped["s"].append("".join(texts(by_path(step)) + "|" for step in steps))
        stepped["b"].append("".join(texts(step) + "|" for step in steps))
    every = program.path.parent / "all.tix"

    def agree(requests: list[str], wanted: list[str]) -> None:
        for request, got, want in zip(requests, program.ask(requests, every), wanted, strict=True):
            if got != want:
                fail(f"{request}: the program prints {got}; expected {want}")

    for engine, want in wanted.items():
        agree([q.text(engine, fuel, more) for q, fuel, more in asked], want)
    for engine, want in (("s", stepped["s"]), ("r", stepped["s"]), ("b", stepped["b"])):
        agree([q.text(engine, 0, 5) for q in queries], want)

    def noticed(engine: str) -> int:
        answers = program.ask([q.text(engine, fuel, more) for q, fuel, more in asked], every)
        return sum(got != want for got, want in zip(answers, wanted["u"], strict=True))

    any_change, along = noticed("x"), noticed("y")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not any_change or not along or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} pairs of fuel, {sum(text.count(';') for text in wanted['u'])} updates and {sum(text.count(';') for text in wanted['l'])} longer routes, the old table with both, and two tables compared",
            f"compared: {len(queries)} searches in five steps of one unit: with the stopped paths kept, found anew, and by two tables for each step",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: every changed end taken for a result, in {any_change} pairs; numbers along the paths, in {along}",
            f"refused: {len(MALFORMED)} malformed requests"]


# With key 0 false there is a full tree over the next keys, up to `depth`, which is finished early. With key 0 true every key must
# be true in turn, so that each unit settles one path, and the only winner comes last.
def one_sided(width: int, depth: int) -> Query:
    def full(key: int) -> Tree:
        return Leaf(3) if key == depth else Draw(key, full(key + 1), full(key + 1))

    chain: Tree = Leaf(5)
    for key in reversed(range(1, width)):
        chain = Draw(key, Leaf(None), chain)
    return Query(tuple(range(width)), (), Draw(0, full(1), chain))


def one_sided_text(width: int, fuel: int, steps: int) -> str:
    """The updates of each step, worked out for this one tree and at least `depth` units before"""
    out = ""
    for paid in range(fuel + 1, fuel + steps + 1):
        # The path that is settled with `paid` units is false at the last of its keys, or is the winner beside it.
        size = 2 ** (width - paid)
        route = " ".join(f"{k}:1" for k in range(paid - 1))
        first = 2 ** width - 2 * size
        rows = [f"{k} lost {route} {paid - 1}:0" for k in range(first, first + size)]
        if paid == width:
            rows.append(f"{first + size} won=5 {route} {paid - 1}:1")
        out += shown(rows) + "|"
    return out


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    fuel: int
    steps: int
    want: str


def loads(sizes: tuple[tuple[int, int], ...]) -> Iterator[Load]:
    """The last four steps, up to the winner"""
    for width, depth in sizes:
        yield Load(f"{width} keys, 4 steps, {2 ** (depth - 1)} finished paths", one_sided(width, depth), width - 4, 4, one_sided_text(width, width - 4, 4))


LISTED: Final = 14
SIZES: Final = ((8, 4), (11, 7), (14, 4), (14, 10), (64, 4), (64, 10))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: draws and ends of the tree looked at for stopped paths (stops) and for new ends (ends), positions of the request",
             "passed for numbers (spots), and nodes that assignments pass one by one (fate)",
             "request | engine | stops | ends | spots | fate"]
    for load in loads(SIZES):
        for engine in "srb" if len(load.query.keys) <= LISTED else "sr":
            answer, text = program.work(load.query.text(engine, load.fuel, load.steps))
            if answer != load.want:
                fail(f"{load.name}, {engine}: {answer}; expected {load.want}")
            own = program.functions(text, "CA26G.Update")
            cells = (own["stops"], program.functions(text, "CA20C.Ends")["ends"], own["spots"], program.functions(text, "CA20C.Assign")["fate"])
            lines.append(" | ".join([load.name, engine, *map(str, cells)]))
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
    for load in loads(SIZES):
        for engine in "srb" if len(load.query.keys) <= LISTED else "sr":
            plan.append((load.name, engine, [load.query.text(engine, load.fuel, load.steps)], [load.want]))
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
