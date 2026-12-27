#!/usr/bin/env python3
"""Step CA30H: rows and routes for many numbers at once, compiled. What is printed is compared with an account that makes every assignment and
follows it on its own, and what the program does is counted and timed (doc/reports/REPORT-CA30H.md).
Run by hand; the study's check covers agda/clients/CA30H and agda/test/refused/CA30H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30h/run.py record'         the same, but write agda/ca30h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import count, product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30h" / "recorded.txt"
MALFORMED: Final = ("b", "b 1", "b 1 0 1 1", "b 9 0 1 1 1 0 0 0 7 0 0", "b 1 0 1 1 1 0 0 0 7 1 0", "b 1 0 1 1 1 0 0 0 7 1 0 1 0 2", "b 1 0 1 1 1 0 0 0 7 1 0 1 0 3 0",
                    "b 1 0 1 1 1 0 1 0 2 0 7 0 0", "b 1 0 1 1 1 0 0 1 0 0 7 0 0", "b 1 0 1 1 1 0 0 0 7 0 0 0", "q 1 0 1 1 1 0 0 0 7 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30h: {message}")


type Term = Literal["0", "1"] | int


@dataclass(frozen=True)
class Guard:
    """Two terms that are equal, or different. A term is a constant bit, or a position of the block."""
    differ: bool
    left: Term
    right: Term

    def numbers(self) -> list[int]:
        return [int(self.differ), *(int(t) if isinstance(t, str) else 2 + t for t in (self.left, self.right))]

    def holds(self, drawn: tuple[int, ...]) -> bool:
        left, right = (int(t) if isinstance(t, str) else drawn[t] for t in (self.left, self.right))
        return (left != right) == self.differ


@dataclass(frozen=True)
class Block:
    name: int
    drawn: tuple[int, ...]
    guards: tuple[Guard, ...]


@dataclass(frozen=True)
class Split:
    key: int
    left: "Plan"
    right: "Plan"


type Plan = Block | Split


def written(p: Plan) -> list[int]:
    match p:
        case Block(name, drawn, guards):
            return [0, name, len(drawn), *drawn, len(guards), *(n for g in guards for n in g.numbers())]
        case Split(key, left, right):
            return [1, key, *written(left), *written(right)]


def keys_of(p: Plan) -> set[int]:
    return set(p.drawn) if isinstance(p, Block) else {p.key} | keys_of(p.left) | keys_of(p.right)


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    plan: Plan

    def text(self, engine: str, wanted: Sequence[int]) -> str:
        decided = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [len(wanted), *wanted, self.fuel, len(self.keys), *self.keys, len(self.given), *decided, *written(self.plan)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own. It knows no store, no numbers of blocks and no order but its own.

@dataclass(frozen=True)
class Listed:
    row: tuple[int, ...]
    block: Block
    drawn: tuple[int, ...]
    route: tuple[tuple[int, int], ...]

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def bare(self) -> str:
        return f"{self.bits()} {self.block.name}:{''.join(map(str, self.drawn))}"

    def text(self, names: list[int]) -> str:
        """The route shows each key by its first place among the requested and the decided ones."""
        route = "".join(f"{names.index(k) if k in names else len(names)}{'+' if b else '-'}" for k, b in self.route)
        return f"{self.bits()} {route} {self.block.name}:{''.join(map(str, self.drawn))}"


def assignments(q: Query) -> Iterator[tuple[tuple[int, ...], dict[int, int]]]:
    """In the lexicographic order of the rows, with the value of each requested or decided key"""
    given = dict(reversed(q.given))
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            yield row, given | value


def passes(b: Block, value: Mapping[int, int]) -> bool:
    drawn = tuple(value.get(k, 0) for k in b.drawn)
    return all(g.holds(drawn) for g in b.guards)


def winners(q: Query) -> list[Listed]:
    listed: list[Listed] = []
    for row, value in assignments(q):
        paid = {k for k, _ in q.given}
        left, p = q.fuel, q.plan
        route: list[tuple[int, int]] = []
        while isinstance(p, Split) and left >= 0:
            if p.key not in paid:
                left -= 1
                paid.add(p.key)
                route.append((p.key, value.get(p.key, 0)))
            p = p.right if value.get(p.key, 0) else p.left
        if isinstance(p, Block) and left >= len(set(p.drawn) - paid) and passes(p, value):
            route += [(k, value.get(k, 0)) for k in dict.fromkeys(p.drawn) if k not in paid]
            listed.append(Listed(row, p, tuple(value.get(k, 0) for k in p.drawn), tuple(route)))
    return listed


def shown(rows: Iterable[str | None]) -> str:
    return "".join(f"{'-' if row is None else row};" for row in rows)


def small(rng: random.Random) -> Iterator[Query]:
    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))

    def plan(depth: int, names: Iterator[int]) -> Plan:
        if depth and rng.random() < .8:
            return Split(rng.randrange(4), plan(depth - 1, names), plan(depth - 1, names))
        drawn = tuple(rng.randrange(4) for _ in range(rng.randrange(4)))

        def term() -> Term:
            return rng.randrange(len(drawn)) if drawn and rng.random() < .85 else rng.choice(("0", "1"))

        return Block(next(names), drawn, tuple(Guard(rng.random() < .5, term(), term()) for _ in range(rng.randrange(3))))

    for _ in range(60):
        p = plan(3, count())
        yield from (Query(fuel, keys, given, p) for keys, given in product(words, presets) for fuel in (1, 2, 3, 5))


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
    for part in ("src", "clients", "ca30h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca30h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca30h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def names_of(q: Query) -> list[int]:
    return [*q.keys, *(k for k, _ in q.given)]


def compared(program: Program) -> list[str]:
    rng = random.Random(1202)
    asked: list[tuple[Query, list[int]]] = []
    wanted: list[str] = []
    bare: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(1148)):
        rows = winners(q)
        whole = len(rows)
        # Numbers in no order, with repeats, and some past the end
        numbers = [rng.randrange(whole + 2) for _ in range(rng.randrange(9))]
        picked = [rows[k] if k < whole else None for k in numbers]
        asked.append((q, numbers))
        wanted.append(shown(r.text(names_of(q)) if r else None for r in picked))
        bare.append(shown(r.bare() if r else None for r in picked))
        unlimited = winners(Query(100, q.keys, q.given, q.plan))
        there = [r for r in picked if r]
        seen["queries"] += 1
        seen["  with no number at all"] += not numbers
        seen["  with a number twice"] += len(set(numbers)) < len(numbers)
        seen["  with a number past the end between two others"] += any(r is None for r in picked[1:-1])
        seen["  with numbers that aren't in rising order"] += numbers != sorted(numbers)
        seen["  with a row that only too little fuel keeps out"] += len(unlimited) > whole
        seen["  with an earlier decision on a key of the plan"] += bool(keys_of(q.plan) & {k for k, _ in q.given})
        seen["  with one route for two different rows"] += len({r.route for r in there}) < len({r.row for r in there})
        seen["numbers"] += len(numbers)
        seen["  past the end"] += len(numbers) - len(there)
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([q.text(engine, numbers) for q, numbers in asked], every)

    for engine, want in (("b", wanted), ("r", wanted), ("p", bare), ("c", bare)):
        for (q, numbers), got, expected in zip(asked, ask(engine), want, strict=True):
            if got != expected:
                fail(f"{q.text(engine, numbers)}: the program prints {got}; expected {expected}")
    preset = sum(got != want for got, want in zip(ask("x"), wanted, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not preset or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} queries: rows with routes, together and one by one, and the same rows without routes",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the rows taken as decided before, in {preset} queries",
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    numbers: list[int]
    wants: Mapping[str, str]


def comb(width: int, splits: int) -> Query:
    """Splits on the last keys of the request, in a full tree, so that the blocks take turns at every row. Each block draws the
    first four keys and wants the first two to differ. The other keys are asked by nobody."""
    names = count()

    def plan(keys: tuple[int, ...]) -> Plan:
        if not keys:
            return Block(next(names), (0, 1, 2, 3), (Guard(True, 0, 1),))
        return Split(keys[0], plan(keys[1:]), plan(keys[1:]))
    return Query(splits + 4, tuple(range(width)), (), plan(tuple(range(width - splits, width))))


type Shown = tuple[str, str]


def route_of(row: str, keys: Iterable[int]) -> str:
    return "".join(f"{key}{'+' if row[key] == '1' else '-'}" for key in keys)


def comb_row(width: int, splits: int, k: int) -> Shown:
    """Worked out for this plan, with the route and without: the first key decides the second, and the last bits are the block."""
    digits = f"{k:0{width - 1}b}"
    row = digits[0] + str(1 - int(digits[0])) + digits[1:]
    label = f"{int(row[-splits:], 2)}:{row[:4]}"
    return f"{row} {route_of(row, (*range(width - splits, width), *range(4)))} {label}", f"{row} {label}"


def deep(width: int, splits: int) -> Query:
    """The same, but each block draws all other keys. So the search has very many paths."""
    names = count()
    inner = tuple(range(width - splits))

    def plan(keys: tuple[int, ...]) -> Plan:
        if not keys:
            return Block(next(names), inner, (Guard(True, 0, 1),))
        return Split(keys[0], plan(keys[1:]), plan(keys[1:]))
    return Query(width, tuple(range(width)), (), plan(tuple(range(width - splits, width))))


def deep_row(width: int, splits: int, k: int) -> Shown:
    row = comb_row(width, splits, k)[1].split()[0]
    label = f"{int(row[-splits:], 2)}:{row[:width - splits]}"
    return f"{row} {route_of(row, (*range(width - splits, width), *range(width - splits)))} {label}", f"{row} {label}"


ENGINES: Final = "crpb"


def load(name: str, query: Query, row: Callable[[int], Shown], numbers: list[int]) -> Load:
    whole = 2 ** (len(query.keys) - 1)
    rows = [row(k) if k < whole else (None, None) for k in numbers]
    routes, bare = shown(with_route for with_route, _ in rows), shown(without for _, without in rows)
    return Load(name, query, numbers, {"r": routes, "b": routes, "c": bare, "p": bare})


def loads() -> Iterator[Load]:
    rng = random.Random(30)

    def mixed(numbers: Iterable[int]) -> list[int]:
        """In no order"""
        return rng.sample(ordered := list(numbers), len(ordered))

    for name, query, row in (("64 keys, 32 blocks of 4 draws", comb(64, 5), partial(comb_row, 64, 5)), ("64 keys, 4 blocks of 62 draws", deep(64, 2), partial(deep_row, 64, 2))):
        whole = 2 ** (len(query.keys) - 1)
        yield load(f"{name}, 1 row", query, row, [whole // 2])
        for amount in (32, 256):
            yield load(f"{name}, {amount} neighbours", query, row, mixed(range(whole // 2 - amount // 2, whole // 2 + amount // 2)))
            yield load(f"{name}, {amount} far apart", query, row, mixed(whole // amount * i + 5 * i % 7 for i in range(amount)))
        yield load(f"{name}, 1 row 256 times", query, row, [whole // 2] * 256)
        yield load(f"{name}, 256 past the end", query, row, [whole + i for i in range(256)])


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Rows by number: labels of blocks looked through (going), and bits of a block's form worked out (val). Replay: draws followed, one",
             "time for all rows that agree so far where they are asked together (draws), looks for a draw's key among the decisions (decided), and rows asked for the bit of a key",
             "(assigned). Engines: c rows one by one, by CA27P; p rows together; r rows and routes one by one, by CA29G; b rows and routes together",
             "request | engine | going | val | draws | decided | assigned"]
    for item in loads():
        for engine in ENGINES:
            answer, ticks = program.work(item.query.text(engine, item.numbers))
            if answer != item.wants[engine]:
                fail(f"{item.name}, {engine}: {answer}; expected {item.wants[engine]}")
            assign = program.functions(ticks, "CA20C.Assign")
            cells = (program.functions(ticks, "CA27P.Merge")["going"], program.functions(ticks, "CA13H.Store")["val"], assign["fateC"] + program.functions(ticks, "CA30H.Batch")["fatesC"],
                     program.functions(ticks, "Kics.Runtime")["decided"], assign["assigned"])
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
        for engine in ENGINES:
            plan.append((item.name, engine, [item.query.text(engine, item.numbers)], [item.wants[engine]]))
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
