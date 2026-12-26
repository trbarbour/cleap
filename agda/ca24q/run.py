#!/usr/bin/env python3
"""Step CA24Q: a page of the table carried over to more fuel, compiled. What is printed is compared with an account that follows
each assignment on its own with both amounts of fuel and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA24Q.md).
Run by hand; the study's check covers agda/clients/CA24Q and agda/test/refused/CA24Q only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24q/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24q/run.py record'         the same, but write agda/ca24q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24q/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca24q" / "recorded.txt"
MALFORMED: Final = ("m", "m 0 1", "m 0 1 1 1 1 0", "m 0 1 1 1 1 0 0", "m 0 1 1 1 2 0 0 0 7", "m 0 1 1 1 1 0 1 0 0 7", "m 0 1 1 1 1 0 0 2 0 0 7",
                          "m 0 1 1 1 1 0 0 0 7 0", "q 0 1 1 1 1 0 0 0 7", "m 0 1 1 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24q: {message}")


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
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str, start: int, many: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [start, many, self.fuel, self.more, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, once with each amount of fuel, and both tables are sorted by
# the bits that the paths paid for. Rows of the same path keep the request's order. It knows no blocks and no sizes.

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


def table(q: Query, fuel: int) -> list[Listed]:
    """In the order of the paths"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            listed.append(Listed(row, followed(q.tree, given | value, given, fuel)))
    return sorted(listed, key=lambda r: tuple(b for _, b in r.end.route))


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
                yield from (Query(fuel, more, keys, settled, t) for fuel, more in ((0, 1), (0, 4), (1, 1), (2, 1), (1, 3), (3, 0), (4, 2)))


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
    for part in ("src", "clients", "ca24q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca24q", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca24q" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, int]] = []
    pages: list[str] = []
    places: list[str] = []
    wins: list[str] = []
    seen = Counter[str]()
    rng = random.Random(24)
    for q in small(random.Random(22)):
        before, after = table(q, q.fuel), table(q, q.fuel + q.more)
        whole = len(before)
        position = {r.row: k for k, r in enumerate(after)}
        moved = [position[r.row] for r in before]
        won = [[r.end.fate == "won" for r in rows] for rows in (before, after)]
        # A cut between two rows that stopped at the same place
        torn = [0 < k < whole and before[k].end.fate == "halted" and before[k].end.route == before[k - 1].end.route for k in range(2 * whole + 9)]
        seen["queries"] += 1
        seen["  whose order changes"] += moved != sorted(moved)
        seen["  with halted rows beside others"] += len({r.end.fate == "halted" for r in before}) == 2
        for start, many in {(0, whole + 1), (whole, 2), *((rng.randrange(whole + 2), rng.randrange(6)) for _ in range(5))}:
            asked.append((q, start, many))
            page = moved[start:start + many]
            pages.append(shown([f"{k} {after[k].text()}" for k in page]))
            places.append(shown([str(k) for k in page]))
            gains = []
            for n, k in enumerate(page, start):
                first = next(j for j in range(n, -1, -1) if j == 0 or before[j].end.route != before[j - 1].end.route)
                old, gain, new = sum(won[0][:n]), sum(won[1][:first]) - sum(won[0][:first]), sum(won[1][:k])
                if won[0][n] and old + gain != new:
                    fail(f"{q.text('m', start, many)}: the account finds a winner whose number doesn't add up")
                gains.append((won[0][n], old, gain, new))
            wins.append(f"{int(not torn[start])}{int(not torn[start + many])} {shown([f'{a}+{g}:{b}' for _, a, g, b in gains])}")
            same = sorted(page) == list(range(start, start + len(page)))
            cut = torn[start] or torn[start + many]
            if not cut and not same:
                fail(f"{q.text('m', start, many)}: the account finds a page that isn't cut and is scattered")
            seen["pages not cut"] += not cut
            seen["  whose rows change places"] += not cut and page != sorted(page)
            seen["pages cut, and in one piece in the same place by luck"] += cut and same
            seen["pages cut and moved or scattered"] += not same
            seen["pages with a winner whose number among the winners changes"] += any(old and gain for old, _, gain, _ in gains)
    every = program.path.parent / "all.tix"

    def said(engine: str) -> list[str]:
        return program.ask([q.text(engine, start, many) for q, start, many in asked], every)

    for engine, wanted in (("m", pages), ("r", pages), ("p", pages), ("s", wins)):
        for (q, start, many), got, want in zip(asked, said(engine), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, start, many)}: the program prints {got}; expected {want}")
    # Counting on doesn't know where the table ends, so only the rows that exist are compared.
    reread, counted_on = (sum(not got.startswith(want) for got, want in zip(said(engine), wanted, strict=True)) for engine, wanted in (("x", pages), ("y", places)))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not reread or not counted_on or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} pages, {sum(text.count(';') for text in pages)} rows: end by end, row by row, with a pass for each row, and the clean cuts with the numbers among the winners",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the same numbers read again, in {reread} pages; counting on from the first row, in {counted_on}",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests. Their pages are worked out from the positions of the paths' bits, for these trees alone.

def comb(depth: int, width: int) -> Tree:
    """Draws the last key first, and goes on only after 1"""
    t: Tree = Leaf(99)
    for n in reversed(range(depth)):
        t = Draw(width - 1 - n, Leaf(n), t)
    return t


def full(depth: int, value: int = 0) -> Tree:
    """Draws the keys from the last to the first, on every side"""
    return Leaf(value) if depth == 0 else Draw(depth - 1, full(depth - 1, 2 * value), full(depth - 1, 2 * value + 1))


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    start: int
    many: int
    want: str


def last_of_comb(name: str, width: int, depth: int, fuel: int, more: int, many: int) -> Load:
    """The last rows. All of them have 1 at the keys paid for before; the open keys count up, the first one highest."""
    lines = []
    for n in range(2 ** (width - fuel) - many, 2 ** (width - fuel)):
        row = f"{n:0{width - fuel}b}" + "1" * fuel
        route: list[int] = []
        t = comb(depth, width)
        while isinstance(t, Draw) and len(route) < fuel + more:
            route.append(t.key)
            t = t.right if row[t.key] == "1" else t.left
        if isinstance(t, Draw) or t.value is None:
            fail("the load is wrong")
        paid = "".join(row[k] for k in route)
        position = int(paid + "".join(b for k, b in enumerate(row) if k not in route), 2)
        lines.append(f"{position} {row} won={t.value} " + " ".join(f"{k}:{row[k]}" for k in route))
    return Load(name, Query(fuel, more, tuple(range(width)), (), comb(depth, width)), 2 ** width - many, many, shown(lines))


def every_row(name: str, width: int, fuel: int) -> Load:
    """The whole table. With all its fuel a path has the bits from the last key to the first."""
    lines = []
    for k in range(2 ** width):
        early, rest = f"{k:0{width}b}"[:fuel], f"{k:0{width}b}"[fuel:]
        row = rest + early[::-1]
        lines.append(f"{int(row[::-1], 2)} {row} won={int(row[::-1], 2)} " + " ".join(f"{n}:{row[n]}" for n in reversed(range(width))))
    return Load(name, Query(fuel, width - fuel, tuple(range(width)), (), full(width)), 0, 2 ** width, shown(lines))


def loads() -> Iterator[tuple[Load, str]]:
    """Each with its engines. Row by row, 256 keys take minutes. For one row a pass for each row is the same as one pass."""
    for many in (1, 8, 64):
        yield last_of_comb(f"64 keys, {many} row{"s"[:many > 1]} of one finished end", 64, 16, 16, 8, many), "mr" if many == 1 else "mpr"
        yield last_of_comb(f"64 keys, {many} row{"s"[:many > 1]} of one halted end", 64, 16, 8, 8, many), "mr" if many == 1 else "mpr"
    yield last_of_comb("256 keys, 64 rows of one finished end", 256, 16, 16, 8, 64), "mp"
    yield last_of_comb("256 keys, 1 row of a halted end", 256, 16, 8, 8, 1), "m"
    yield every_row("8 keys, 256 rows, each a finished end", 8, 8), "mpr"
    yield every_row("8 keys, 256 rows of 16 halted ends", 8, 4), "mpr"


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: draws looked at by the pass over the page (movedC), by carrying a row (carryC), by finding its place",
             "again (place-atC), and by going on below a halted draw (rank-ofC, fateC); all functions of the solver that lists completions",
             "request | engine | movedC | carryC | place-atC | rank-ofC | fateC | solver"]
    for load, engines in loads():
        for engine in engines:
            answer, text = program.work(load.query.text(engine, load.start, load.many))
            if answer != load.want:
                fail(f"{load.name}: {answer}; expected {load.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            place = program.functions(text, "CA21G.Position")
            cells = (program.functions(text, "CA24Q.Refine")["movedC"], program.functions(text, "CA23E.Carry")["carryC"], place["place'45'atC"], place["rank'45'ofC"],
                     program.functions(text, "CA20C.Assign")["fateC"])
            if solver or bool(cells[0]) != (engine != "r") or bool(cells[1]) != (engine == "r"):
                fail(f"{load.name}, {engine}: entered {cells}, and the solver {solver} times")
            lines.append(" | ".join([load.name, engine, *map(str, cells), str(solver)]))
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
    for load, engines in loads():
        for engine in engines:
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
