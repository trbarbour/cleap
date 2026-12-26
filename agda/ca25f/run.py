#!/usr/bin/env python3
"""Step CA25F: the k-th success in the order of the request, compiled. What is printed is compared with an account that lists
the assignments, follows each one and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA25F.md).
Run by hand; the study's check covers agda/clients/CA25F and agda/test/refused/CA25F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25f/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25f/run.py record'         the same, but write agda/ca25f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25f/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca25f" / "recorded.txt"
MALFORMED: Final = ("s", "s 0", "s 0 1 1 0", "s 0 1 1 0 0", "s 0 1 2 0 0 0 7", "s 0 1 1 0 1 0 0 7", "s 0 1 1 0 0 2 0 0 7", "s 0 1 1 0 0 0 7 0", "q 0 1 1 0 0 0 7", "s 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25f: {message}")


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

    def text(self, engine: str, k: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [k, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and the ones that win are kept. The order of the paths comes
# from sorting them by the bits that they paid for. It knows no blocks and no sizes.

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

    def text(self) -> str:
        return " ".join([self.bits(), str(self.end.value), *(f"{k}:{b}" for k, b in self.end.route)])


def winners(q: Query) -> list[Listed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            end = followed(q.tree, given | value, given, q.fuel)
            if end.fate == "won":
                listed.append(Listed(row, end))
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
    for part in ("src", "clients", "ca25f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca25f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca25f" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def counts(rows: list[Listed], k: int) -> str:
    if k >= len(rows):
        return f"none {len(rows)}"
    row = rows[k].row
    return " ".join([rows[k].bits(), *(str(sum(r.row[:n] == row[:n] for r in rows)) for n in range(len(row) + 1))])


def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int]] = []
    plain: list[str] = []
    paths: list[str] = []
    counted_on: list[str] = []
    queries: list[tuple[Query, int]] = []
    seen = Counter[str]()
    for q in small(random.Random(22)):
        rows = winners(q)
        ordered = by_path(rows)
        seen["queries"] += 1
        seen["  whose successes stand in another order than their paths"] += rows != ordered
        seen["  without a success"] += not rows
        queries.append((q, sum(not r.row[0] for r in rows) if q.keys else 0))
        # Every success, and the first number past them
        for k in range(len(rows) + 1):
            asked.append((q, k))
            plain.append(rows[k].text() if k < len(rows) else "none")
            paths.append(ordered[k].text() if k < len(rows) else "none")
            counted_on.append(counts(rows, k))
    every = program.path.parent / "all.tix"

    for engine, wanted in (("s", plain), ("t", plain), ("p", paths), ("c", counted_on)):
        for (q, k), got, want in zip(asked, program.ask([q.text(engine, k) for q, k in asked], every), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, k)}: the program prints {got}; expected {want}")
    named = [(q, n) for q, n in queries if q.keys]
    for (q, n), got in zip(named, program.ask([q.text("a", 0) for q, _ in named], every), strict=True):
        if int(got) != n:
            fail(f"{q.text('a', 0)}: the program prints {got}; expected {n}")
    decided = sum(int(got) != n for (_, n), got in zip(named, program.ask([q.text("x", 0) for q, _ in named], every), strict=True))
    by_paths = sum(a != b for a, b in zip(plain, paths, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not decided or not by_paths or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} numbers, one past the end of each query: by the selector, from the table, by CA23P in the order of the paths, and the counts of all beginnings of the row",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: CA23P's answer for the request's order, at {by_paths} numbers; the first key taken as decided, in {decided} of {len(named)} queries",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth
# leaf fails. The drawn keys are the last ones, the last first, or the first ones, in order.

@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    query: Query
    k: int
    want: str


def full(keys: tuple[int, ...], number: int = 0) -> Tree:
    if not keys:
        return Leaf(number if number % 4 else None)
    return Draw(keys[0], full(keys[1:], 2 * number), full(keys[1:], 2 * number + 1))


def load(name: str, engines: str, width: int, drawn: tuple[int, ...], last: bool) -> Load:
    query = Query(len(drawn), tuple(range(width)), (), full(drawn))
    total = 3 * 2 ** (width - 2)
    if last:
        ones = 2 ** len(drawn) - 1
        return Load(name, engines, query, total - 1, " ".join(["1" * width, str(ones), *(f"{n}:1" for n in drawn)]))
    for k in range(2 ** width):
        row = f"{k:0{width}b}"
        number = int("".join(row[n] for n in drawn), 2)
        if number % 4:
            return Load(name, engines, query, 0, " ".join([row, str(number), *(f"{n}:{row[n]}" for n in drawn)]))
    fail("the tree has no answer")


def loads() -> Iterator[Load]:
    for width in (10, 14, 16):
        for last in (False, True):
            yield load(f"{width} keys, 16 paths, orders differ, {'last' if last else 'first'}", "st", width, tuple(range(width - 1, width - 5, -1)), last)
    for width in (64, 256):
        yield load(f"{width} keys, 16 paths, orders differ, last", "s", width, tuple(range(width - 1, width - 5, -1)), True)
        yield load(f"{width} keys, 16 paths, orders agree, last", "sp", width, tuple(range(4)), True)
    yield load("64 keys, 1024 paths, orders differ, last", "s", 64, tuple(range(63, 53, -1)), True)
    yield load("64 keys, 1024 paths, orders agree, last", "sp", 64, tuple(range(10)), True)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: the ends of the search (ends), the paths looked at for a key's bit (kept-one), the rows of the table that are",
             "followed through the tree (own-place), CA23P's step over a path (choose), and all functions of the solver that lists completions",
             "request | engine | ends | kept-one | rows followed | choose | solver"]
    for item in loads():
        for engine in item.engines:
            answer, text = program.work(item.query.text(engine, item.k))
            if answer != item.want:
                fail(f"{item.name}, {engine}: {answer}; expected {item.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            followed_rows = program.functions(text, "CA24L.Slice")["own'45'place"]
            if engine != "t" and (solver or followed_rows):
                fail(f"{item.name}, {engine}: the solver is entered {solver} times, and {followed_rows} rows are followed")
            cells = (program.functions(text, "CA20C.Ends")["ends"], program.functions(text, "CA25F.Select")["kept'45'one"], followed_rows, program.functions(text, "CA23P.Select")["choose"], solver)
            lines.append(" | ".join([item.name, engine, *map(str, cells)]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"
REPEATED: Final = 1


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
            plan.append((item.name, engine, [item.query.text(engine, item.k)] * REPEATED, [item.want] * REPEATED))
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
