#!/usr/bin/env python3
"""Step CA27G: an index for many selections in the order of the request, compiled. What is printed is compared with an account that
lists the assignments, follows each one and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA27G.md).
Run by hand; the study's check covers agda/clients/CA27G and agda/test/refused/CA27G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27g/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27g/run.py record'         the same, but write agda/ca27g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27g/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca27g" / "recorded.txt"
MALFORMED: Final = ("i", "i 0", "i 1 0 1 1 0", "i 1 0 1 1 0 0", "i 3 0 1 1 0 0 0 7", "i 1 0 1 2 0 0 0 7", "i 1 0 1 1 0 1 0 0 7", "i 1 0 1 1 0 0 0 7 0", "q 1 0 1 1 0 0 0 7", "i 1 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27g: {message}")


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

    def text(self, engine: str, asked: tuple[int, ...]) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [len(asked), *asked, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and the ones that win are kept. What an index should hold is
# worked out from the set of places that the numbers pass, each named by the bits that were taken at drawn keys. It keeps no tree.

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


type Taken = tuple[tuple[int, int], ...]
# A place: how many open keys were read before it, and the bits taken at those that a path there had drawn
type Spot = tuple[int, Taken]


def holding(q: Query, rows: list[Listed], asked: tuple[int, ...]) -> tuple[int, int, int]:
    """Places read, cells, and paths in the cells, after these numbers"""
    given = dict(q.given)
    routes = {r.end.route for r in rows}
    opens = [n for n, k in enumerate(q.keys) if k not in given and k not in q.keys[:n]]

    def left(taken: Taken) -> list[Taken]:
        return [r for r in routes if all(dict(r).get(k, b) == b for k, b in taken)]

    def splits(at: Spot) -> bool:
        return any(q.keys[opens[at[0]]] in dict(r) for r in left(at[1]))

    if not asked:
        return 0, 1, len(routes)
    seen: set[Spot] = set()
    for k in asked:
        at: Spot = (0, ())
        for n in opens:
            seen.add(at)
            # A number past the end goes to the true side everywhere.
            taken = (q.keys[n], rows[k].row[n] if k < len(rows) else 1)
            at = (at[0] + 1, (*at[1], taken) if splits(at) else at[1])
        seen.add(at)
    read = {at for at in seen if at[0] < len(opens)}
    cells = [len(left(at[1])) for at in seen - read]
    for at in read:
        if splits(at):
            for b in (0, 1):
                side = (*at[1], (q.keys[opens[at[0]]], b))
                if (at[0] + 1, side) not in seen:
                    # The false side was made for its count. The true side is still to be taken from all paths.
                    cells.append(len(left(at[1] if b else side)))
    return len(read), len(cells), sum(cells)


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
    for part in ("src", "clients", "ca27g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca27g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca27g" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    rng = random.Random(23)
    asked: list[tuple[Query, tuple[int, ...]]] = []
    answers: list[str] = []
    held: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(22)):
        rows = winners(q)
        n = len(rows)
        seen["queries"] += 1
        seen["  without a success"] += not rows
        # All numbers forwards and backwards; a mixed history with repeats and numbers past the end; a short one; none
        for history in (tuple(range(n + 1)), tuple(range(n, -1, -1)), tuple(rng.randrange(n + 3) for _ in range(8)), (rng.randrange(n + 1),), ()):
            asked.append((q, history))
            answers.append("".join((rows[k].text() if k < n else "none") + ";" for k in history))
            held.append(" ".join(map(str, holding(q, rows, history))))
            seen["histories"] += 1
            seen["  numbers in them"] += len(history)
            seen["  numbers past the end"] += sum(k >= n for k in history)
    every = program.path.parent / "all.tix"
    for engine, wanted in (("i", answers), ("p", answers), ("s", answers), ("h", held)):
        for (q, ks), got, want in zip(asked, program.ask([q.text(engine, ks) for q, ks in asked], every), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, ks)}: the program prints {got}; expected {want}")
    stale = sum(got != want for got, want in zip(program.ask([q.text("w", ks) for q, ks in asked], every), answers, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not stale or not all(seen.values()):
        fail("the cases are too weak")
    return ["compared, each history: the answers of one index, of the selector that starts again on the paths, and of CA25F's; and what the index holds afterwards",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: an index made with one unit of fuel less, in {stale} histories",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth
# leaf fails. The drawn keys are the last ones, the last first, or the first ones, in order.

@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    query: Query
    asked: tuple[int, ...]
    want: str


def full(keys: tuple[int, ...], number: int = 0) -> Tree:
    if not keys:
        return Leaf(number if number % 4 else None)
    return Draw(keys[0], full(keys[1:], 2 * number), full(keys[1:], 2 * number + 1))


def winner(width: int, drawn: tuple[int, ...], k: int) -> str:
    """The k-th success, found by halving over the rows, whose winners are counted from the leaf numbers"""
    ends = [{key: end >> (len(drawn) - 1 - at) & 1 for at, key in enumerate(drawn)} for end in range(2 ** len(drawn)) if end % 4]

    def below(row: int) -> int:
        """How many successes stand before this row"""
        bits = [row >> (width - 1 - n) & 1 for n in range(width)]
        total, fitting = 0, ends
        for n, b in enumerate(bits):
            if b:
                total += sum(end.get(n, 0) == 0 for end in fitting) * 2 ** sum(m not in drawn for m in range(n + 1, width))
            fitting = [end for end in fitting if end.get(n, b) == b]
        return total

    low, high = 0, 2 ** width - 1
    # The last row that has no more than k successes before it
    while low < high:
        middle = (low + high + 1) // 2
        low, high = (middle, high) if below(middle) <= k else (low, middle - 1)
    row = f"{low:0{width}b}"
    number = int("".join(row[n] for n in drawn), 2)
    if number % 4 == 0:
        fail(f"number {k} isn't a success")
    return " ".join([row, str(number), *(f"{n}:{row[n]}" for n in drawn)])


def loads() -> Iterator[Load]:
    for width, drawn, title in ((16, tuple(range(15, 11, -1)), "16 keys, 16 paths, orders differ"),
                                (64, tuple(range(63, 59, -1)), "64 keys, 16 paths, orders differ"),
                                (256, tuple(range(255, 251, -1)), "256 keys, 16 paths, orders differ"),
                                (256, tuple(range(4)), "256 keys, 16 paths, orders agree"),
                                (64, tuple(range(63, 53, -1)), "64 keys, 1024 paths, orders differ"),
                                (64, tuple(range(3, 63, 6)), "64 keys, 1024 paths, drawn keys spread")):
        query = Query(len(drawn), tuple(range(width)), (), full(drawn))
        total = 3 * 2 ** (width - 2)
        middle = total // 3
        for kind, asked in (("one number", (middle,)), ("32 times the same", (middle,) * 32), ("32 neighbours", tuple(range(middle, middle + 32))),
                            ("32 far apart", tuple(total * n // 32 + n for n in range(32)))):
            known = {k: winner(width, drawn, k) for k in dict.fromkeys(asked)}
            yield Load(f"{title}, {kind}", "ips" if kind in ("one number", "32 far apart") else "ip", query, asked, "".join(known[k] + ";" for k in asked))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: places of the search (search), and paths looked at for a key's bit: is the key drawn (drawn), a path halved",
             "(halved), one side taken (kept-one); then what the index holds: places, cells, paths in the cells",
             "request | engine | search | drawn | halved | kept-one | places | cells | paths"]
    for item in loads():
        for engine in item.engines:
            answer, text = program.work(item.query.text(engine, item.asked))
            if answer != item.want:
                fail(f"{item.name}, {engine}: {answer}; expected {item.want}")
            index = program.functions(text, "CA27G.Index")
            held = program.work(item.query.text("h", item.asked))[0].split() if engine == "i" else ["-"] * 3
            cells = (program.functions(text, "CA23P.Select")["marked"] + program.functions(text, "CA20C.Ends")["ends"], index["drawn"], index["halved"],
                     program.functions(text, "CA25F.Select")["kept'45'one"], *held)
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
            plan.append((item.name, engine, [item.query.text(engine, item.asked)], [item.want]))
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
