#!/usr/bin/env python3
"""Step CA25H: a page in the order of the request that is brought up to more fuel, compiled. What is printed is compared with an
account that follows each assignment from its start at each amount of fuel and shares no code with it, and what the program does
is counted and timed (doc/reports/REPORT-CA25H.md).
Run by hand; the study's check covers agda/clients/CA25H and agda/test/refused/CA25H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25h/run.py record'         the same, but write agda/ca25h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca25h" / "recorded.txt"
MALFORMED: Final = ("u", "u 0 1", "u 0 1 1 1 1 1 0", "u 0 1 1 1 1 1 0 0", "u 0 1 1 1 1 2 0 0 0 7", "u 0 1 1 1 1 1 0 1 0 0 7", "u 0 1 1 1 1 1 0 0 2 0 0 7",
                          "u 0 1 1 1 1 1 0 0 0 7 0", "q 0 1 1 1 1 1 0 0 0 7", "u 0 1 1 1 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25h: {message}")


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
    more: int
    steps: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str, start: int, many: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [start, many, self.fuel, self.more, self.steps, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made, and followed from its start at each amount of fuel. It knows no blocks and no sizes,
# and nothing goes over from one amount of fuel to the next.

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

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def path(self) -> str:
        end = f"won={self.end.value}" if self.end.fate == "won" else self.end.fate
        return " ".join([end, *(f"{k}:{b}" for k, b in self.end.route)])

    def text(self) -> str:
        return f"{self.bits()} {self.path()}"


def shown(rows: list[str]) -> str:
    return "".join(f"{row};" for row in rows) + "|"


def table(q: Query, fuel: int) -> list[Listed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            listed.append(Listed(row, followed(q.tree, given | value, given, fuel)))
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
    for _ in range(60):
        t = tree(4)
        for keys, given in product(words, presets):
            # The latest decision on a key comes first, and the first one counts.
            settled = tuple(dict(reversed(given)).items())
            if covered(t, frozenset(keys) | {k for k, _ in given}):
                yield from (Query(fuel, more, steps, keys, settled, t) for fuel, more, steps in ((0, 1, 4), (1, 2, 1), (2, 0, 2), (0, 5, 1)))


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
    for part in ("src", "clients", "ca25h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca25h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca25h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, int]] = []
    plain: list[str] = []
    paths: list[str] = []
    seen = Counter[str]()
    rng = random.Random(24)
    for q in small(random.Random(22)):
        tables = [table(q, q.fuel + n * q.more) for n in range(q.steps + 1)]
        ordered = [by_path(rows) for rows in tables]
        whole = len(tables[0])
        seen["queries"] += 1
        # All rows, one past the end, and four pages anywhere
        for start, many in {(0, whole + 1), (whole, 2), *((rng.randrange(whole + 2), rng.randrange(6)) for _ in range(4))}:
            asked.append((q, start, many))
            pages = [rows[start:start + many] for rows in tables]
            plain.append("".join(shown([r.text() for r in page]) for page in pages))
            paths.append("".join(shown([r.text() for r in rows[start:start + many]]) for rows in ordered))
            seen["pages"] += len(pages)
            seen["rows"] += sum(map(len, pages))
            for old, new in zip(pages, pages[1:]):
                for a, b in zip(old, new, strict=True):
                    if a.row != b.row or b.end.route[:len(a.end.route)] != a.end.route or (a.end.fate != "halted" and a != b):
                        fail(f"{q.text('u', start, many)}: the account finds a row that moves, or an end that changes in another way")
                    seen["  halted rows that went on"] += a != b
                    seen["  halted rows that finished"] += a.end.fate == "halted" != b.end.fate
            seen["requests where the page of the paths gets other rows"] += len({tuple(sorted(r.row for r in rows[start:start + many])) for rows in ordered}) > 1
    every = program.path.parent / "all.tix"

    def said(engine: str) -> list[str]:
        return program.ask([q.text(engine, start, many) for q, start, many in asked], every)

    for engine, wanted in (("u", plain), ("r", plain), ("p", paths)):
        for (q, start, many), got, want in zip(asked, said(engine), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, start, many)}: the program prints {got}; expected {want}")
    again, part = (sum(got != want for got, want in zip(said(engine), plain, strict=True)) for engine in "xy")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not again or not part or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} requests, each a page at several amounts of fuel: brought up to date, made again, and CA23H's page of the paths",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: a halted row started again with the new units, in {again} requests; only the new part of the route, in {part}",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a tree that draws the first keys in order and goes on only after 1. So the first rows finish at once, and the
# last ones take all its draws.

def comb(depth: int) -> Tree:
    t: Tree = Leaf(99)
    for n in reversed(range(depth)):
        t = Draw(n, Leaf(n), t)
    return t


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    start: int
    many: int
    want: str


def load(name: str, width: int, depth: int, first: bool, many: int, fuel: int, more: int, steps: int) -> Load:
    query = Query(fuel, more, steps, tuple(range(width)), (), comb(depth))
    start = 0 if first else 2 ** width - many
    pages = []
    for n in range(steps + 1):
        rows = []
        for k in range(start, start + many):
            row = f"{k:0{width}b}"
            drawn = min(row.index("0") + 1 if "0" in row[:depth] else depth, depth)
            paid = min(drawn, fuel + n * more)
            end = "halted" if paid < drawn else f"won={drawn - 1 if row[drawn - 1] == '0' else 99}"
            rows.append(" ".join([row, end, *(f"{i}:{row[i]}" for i in range(paid))]))
        pages.append(shown(rows))
    return Load(name, query, start, many, "".join(pages))


def loads() -> Iterator[Load]:
    yield load("64 keys, 64 rows, all halted until the end, 1 to 16 units in 15 steps", 64, 16, False, 64, 1, 1, 15)
    yield load("64 keys, 64 rows, all finished, 1 to 16 units in 15 steps", 64, 16, True, 64, 1, 1, 15)
    yield load("64 keys, 64 rows, all halted, 15 units and then 1", 64, 16, False, 64, 15, 1, 1)
    yield load("64 keys, 64 rows, all halted, no step", 64, 16, False, 64, 15, 1, 0)
    yield load("256 keys, 8 rows, all halted until the end, 1 to 64 units in 63 steps", 256, 64, False, 8, 1, 1, 63)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: draws passed by the saved page (walkedC), draws passed by the slices (fateC), rows made from the request",
             "(CA24L's rows-from), and all functions of the solver that lists completions",
             "request | engine | walkedC | fateC | rows-from | solver"]
    for item in loads():
        for engine in "ur":
            answer, text = program.work(item.query.text(engine, item.start, item.many))
            if answer != item.want:
                fail(f"{item.name}, {engine}: {answer}; expected {item.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            cells = (program.functions(text, "CA25H.Follow")["walkedC"], program.functions(text, "CA20C.Assign")["fateC"], program.functions(text, "CA24L.Slice")["rows'45'from"])
            if solver or bool(cells[0]) != (engine == "u") or bool(cells[1]) != (engine == "r"):
                fail(f"{item.name}, {engine}: entered {cells}, and the solver {solver} times")
            lines.append(" | ".join([item.name, engine, *map(str, cells), str(solver)]))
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
        for engine in "ur":
            plan.append((item.name, engine, [item.query.text(engine, item.start, item.many)], [item.want]))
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
