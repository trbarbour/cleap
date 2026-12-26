#!/usr/bin/env python3
"""Step CA24L: a slice of the table in the order of the request, compiled. What is printed is compared with an account that lists
the assignments, follows each one and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA24L.md).
Run by hand; the study's check covers agda/clients/CA24L and agda/test/refused/CA24L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24l/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24l/run.py record'         the same, but write agda/ca24l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24l/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca24l" / "recorded.txt"
MALFORMED: Final = ("p", "p 0 1", "p 0 1 1 1 0", "p 0 1 1 1 0 0", "p 0 1 1 2 0 0 0 7", "p 0 1 1 1 0 1 0 0 7", "p 0 1 1 1 0 0 2 0 0 7", "p 0 1 1 1 0 0 0 7 0", "q 0 1 1 1 0 0 0 7", "p 0 1 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24l: {message}")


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

    def text(self, engine: str, start: int, many: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [start, many, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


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

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def path(self) -> str:
        end = f"won={self.end.value}" if self.end.fate == "won" else self.end.fate
        return " ".join([end, *(f"{k}:{b}" for k, b in self.end.route)])

    def text(self) -> str:
        return f"{self.bits()} {self.path()}"


def shown(rows: list[str]) -> str:
    return "".join(f"{row};" for row in rows)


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
    for part in ("src", "clients", "ca24l"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca24l", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca24l" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, int]] = []
    plain: list[str] = []
    crossed: list[str] = []
    seen = Counter[str]()
    rng = random.Random(24)
    for q in small(random.Random(22)):
        rows = table(q)
        paths = by_path(rows)
        ranks = {r.row: k for k, r in enumerate(paths)}
        seen["queries"] += 1
        seen["  whose two orders differ"] += rows != paths
        seen["  with halted rows beside others"] += len({r.end.fate == "halted" for r in rows}) == 2
        seen["  without a row"] += not rows
        whole = len(rows)
        # All rows, one past the end, and four slices anywhere
        for start, many in {(0, whole + 1), (whole, 2), *((rng.randrange(whole + 2), rng.randrange(6)) for _ in range(4))}:
            asked.append((q, start, many))
            part = rows[start:start + many]
            plain.append(shown([r.text() for r in part]))
            crossed.append(shown([f"{r.text()} @{ranks[r.row]} {r.text()}" for r in part]))
    every = program.path.parent / "all.tix"

    def said(engine: str) -> list[str]:
        return program.ask([q.text(engine, start, many) for q, start, many in asked], every)

    for engine, wanted in (("p", plain), ("t", plain), ("b", plain), ("c", crossed)):
        for (q, start, many), got, want in zip(asked, said(engine), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, start, many)}: the program prints {got}; expected {want}")
    by_position, sorted_page = (sum(got != want for got, want in zip(said(engine), plain, strict=True)) for engine in "xy")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not by_position or not sorted_page or not (seen["  whose two orders differ"] and seen["  with halted rows beside others"]):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} slices, {sum(text.count(';') for text in plain)} rows: by the slice, with CA21G's rank and selection for each row, from the whole table, and by sorting all paths",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the ends of the paths by position, in {by_position} slices; a page of the paths sorted afterwards, in {sorted_page}",
            f"refused: {len(MALFORMED)} malformed requests"]


# After key 0 the two sides draw key 1 and the last key in opposite orders, so no request has the order of the paths.
def crossing(width: int) -> Query:
    last = width - 1
    left = Draw(1, Draw(last, Leaf(0), Leaf(1)), Leaf(None))
    right = Draw(last, Draw(1, Leaf(4), Leaf(6)), Draw(1, Leaf(5), Leaf(7)))
    return Query(3, tuple(range(width)), (), Draw(0, left, right))


def crossing_text(width: int, start: int, many: int) -> str:
    """The rows, worked out for this one tree"""
    last, out = width - 1, []
    for k in range(start, min(start + many, 2 ** width)):
        row = f"{k:0{width}b}"
        a, b, c = row[0], row[1], row[last]
        if a == "0":
            path = f"won={c} 0:0 1:0 {last}:{c}" if b == "0" else "lost 0:0 1:1"
        else:
            path = f"won={4 + 2 * int(b) + int(c)} 0:1 {last}:{c} 1:{b}"
        out.append(f"{row} {path}")
    return shown(out)


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    start: int
    many: int
    want: str


def loads(widths: tuple[int, ...], many: int) -> Iterator[Load]:
    for width in widths:
        for name, start in (("first", 0), ("across the middle", 2 ** (width - 1) - many // 2), ("last", 2 ** width - many)):
            yield Load(f"{width} keys, {many} rows, {name}", crossing(width), start, many, crossing_text(width, start, many))


LISTED: Final = 14


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: comparisons with half a block (rows-in), positions where whole blocks are listed (walkC), rows followed through",
             "the tree (own-place), steps of the sort (sorted), and all functions of the solver that lists completions (CA15A.Solve, CA13H.Enumerate)",
             "request | engine | comparisons | walkC | rows followed | sort | solver"]
    for load in [*loads((8, 12, 64, 256), 8), *loads((64,), 32)]:
        for engine in "ptb" if len(load.query.keys) <= LISTED else "p":
            answer, text = program.work(load.query.text(engine, load.start, load.many))
            if answer != load.want:
                fail(f"{load.name}: {answer}; expected {load.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            own = program.functions(text, "CA24L.Slice")
            if engine == "p" and (solver or own["own'45'place"] != load.many):
                fail(f"{load.name}: the solver is entered {solver} times, and {own['own' + chr(39) + '45' + chr(39) + 'place']} rows are followed")
            cells = (own["rows'45'in"], program.functions(text, "CA18D.Order")["walkC"], own["own'45'place"], program.functions(text, "CA24L.Controls")["sorted"], solver)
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
    for load in loads((10, 14, 16, 64, 256), 8):
        for engine in "ptb" if len(load.query.keys) <= 16 else "p":
            plan.append((load.name, engine, [load.query.text(engine, load.start, load.many)], [load.want]))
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
