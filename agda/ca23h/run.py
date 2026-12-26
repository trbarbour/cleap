#!/usr/bin/env python3
"""Step CA23H: a page of the table by path, compiled. What is printed is compared with an account that lists the assignments, sorts
them by their own paths and shares no code with it, and what the program does is counted and timed (doc/reports/REPORT-CA23H.md).
Run by hand; the study's check covers agda/clients/CA23H and agda/test/refused/CA23H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23h/run.py record'         the same, but write agda/ca23h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca23h" / "recorded.txt"
MALFORMED: Final = ("p", "p 0 1 0 1", "p 0 1 1 1 0", "p 0 1 1 1 0 0", "p 0 1 1 2 0 0 0 7", "p 0 1 1 1 0 1 0 0 7", "p 0 1 1 1 0 0 2 0 0 7",
                    "p 0 1 1 1 0 0 0 7 0", "q 0 1 1 1 0 0 0 7")

type Fate = Literal["won", "lost", "halted"]

def fail(message: str) -> NoReturn:
    sys.exit(f"ca23h: {message}")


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
    offset: int
    length: int
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.offset, self.length, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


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


def shown(row: tuple[int, ...], end: Followed) -> str:
    value = "" if end.value is None else f" {end.value}"
    return "".join(map(str, row)) + f" {end.fate}{value}" + "".join(f" {key}:{bit}" for key, bit in end.route)


def printed(rows: list[Listed]) -> str:
    return "".join(shown(r.row, r.end) + ";" for r in rows)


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
                for fuel in range(5):
                    size = len(table(Query(0, 0, fuel, keys, settled, t)))
                    for _ in range(4):
                        yield Query(rng.randrange(size + 3), rng.randrange(size + 2), fuel, keys, settled, t)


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
    for part in ("src", "clients", "ca23h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca23h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca23h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(23)))
    want: list[str] = []
    rows_only: list[str] = []
    seen = Counter[str]()
    for q in asked:
        rows = by_path(table(q))
        page = rows[q.offset:q.offset + q.length]
        want.append(printed(page))
        rows_only.append("".join("".join(map(str, r.row)) + ";" for r in page))
        seen["rows in all pages"] += len(page)
        seen["empty pages"] += not page
        seen["pages that begin past the end"] += q.offset >= len(rows)
        seen["pages cut short by the end"] += q.offset < len(rows) < q.offset + q.length
        seen["pages with rows of more than one path"] += len({r.end.route for r in page}) > 1
        for fate in ("won", "lost", "halted"):
            seen[f"pages with a row that is {fate}"] += any(r.end.fate == fate for r in page)
    every = program.path.parent / "all.tix"

    def answers(engine: str) -> list[str]:
        return program.ask([q.text(engine) for q in asked], every)

    for engine in "prl":
        for q, got, expected in zip(asked, answers(engine), want, strict=True):
            if got != expected:
                fail(f"{q.text(engine)}: the program prints {got}; expected {expected}")
    wrong = {engine: sum(got != expected for got, expected in zip(answers(engine), right, strict=True)) for engine, right in (("s", want), ("x", rows_only))}
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(wrong.values()) or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} pages, by the page, by repeated selection and by the list",
            *(f"  {name}: {amount}" for name, amount in seen.items()),
            f"noticed: the old offset after a crossed split, at {wrong['s']} pages, and the order of the rows, at {wrong['x']}",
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
    engines: str
    want: str
    repeats: int                                    # how often the page is asked for in one timed process, the same for each engine


def account(q: Query) -> str:
    """The page of a tree that draws the first keys, all requested and in this order: its rows are the numbers in binary."""
    width = len(q.keys)
    rows = [tuple((n >> (width - 1 - i)) & 1 for i in range(width)) for n in range(q.offset, min(q.offset + q.length, 2 ** width))]
    return printed([Listed(row, followed(q.tree, dict(zip(q.keys, row, strict=True)), {}, q.fuel)) for row in rows])


def loads() -> Iterator[Load]:
    def load(width: int, draws: int, tree: Tree, kind: str, offset: int, length: int, place: str, engines: str) -> Load:
        q = Query(offset, length, draws, tuple(range(width)), (), tree)
        return Load(f"{width} keys, {kind} of {draws}, {length} {place}", q, engines, account(q), 10 if width < 256 else 1)

    bushy = full(tuple(range(8)))
    for length in (1, 16, 256):
        yield load(14, 8, bushy, "full tree", 0, length, "from the start", "prl")
        yield load(14, 8, bushy, "full tree", 2 ** 13 - (length + 1) // 2, length, "across the middle", "prl")
        yield load(14, 8, bushy, "full tree", 2 ** 14 - length, length, "at the end", "prl")
    slim = comb(tuple(range(16)))
    for width, length, engines in ((64, 1, "pr"), (64, 16, "pr"), (256, 1, "pr"), (256, 16, "p")):
        yield load(width, 16, slim, "comb", 2 ** (width - 1) - (length + 1) // 2, length, "across the middle", engines)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps down the tree and through the keys of a row (places and rows for the page, place-at and row-at for",
             "selection), sizes of blocks worked out from the request (CA21G's block), calls of CA18D's open-keys under them, and all functions of",
             "the solver that lists completions (CA15A.Solve, CA13H.Enumerate)",
             "request | engine | tree steps | row steps | blocks | open-keys | solver"]
    for load in loads():
        for engine in load.engines:
            answer, text = program.work(load.query.text(engine))
            if answer != load.want:
                fail(f"{load.name}: {answer}; expected {load.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            page, one = program.functions(text, "CA23H.Page"), program.functions(text, "CA21G.Position")
            recount = program.functions(text, "CA18D.Word")["open'45'keys"]
            tree, row = page["places"] + one["place'45'at"], page["rows"] + one["row'45'at"]
            if engine != "l" and solver:
                fail(f"{load.name}: the solver is entered {solver} times")
            if engine == "p" and one["block"]:
                fail(f"{load.name}: the page works out {one['block']} blocks")
            lines.append(" | ".join([load.name, engine, *map(str, (tree, row, one["block"], recount, solver))]))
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
    # Each page is asked for equally often by each engine, in one process, and every answer is printed and compared.
    # `d` works out the sizes of the blocks, once a request, and prints their sum.
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for load in loads():
        plan += [(load.name, engine, [load.query.text(engine)] * load.repeats, [load.want] * load.repeats) for engine in load.engines]
    for width, times in ((14, 10), (64, 10), (256, 1)):
        q = Query(0, 0, 0, tuple(range(width)), (), Leaf(None))
        plan.append((f"{width} keys, the sizes alone", "d", [q.text("d")] * times, [str(2 ** width - 1)] * times))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "engine", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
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
