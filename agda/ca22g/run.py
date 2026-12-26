#!/usr/bin/env python3
"""Step CA22G: the k-th successful completion, compiled. What is printed is compared with an account that lists the
assignments, sorts them by their own paths and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA22G.md). Run by hand; the study's check covers agda/clients/CA22G and agda/test/refused/CA22G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22g/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22g/run.py record'         the same, but write agda/ca22g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22g/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca22g" / "recorded.txt"
MALFORMED: Final = ("s", "s 0 1", "s 0 1 1 0", "s 0 1 1 0 0", "s 0 1 2 0 0 0 7", "s 0 1 1 0 1 0 0 7", "s 0 1 1 0 0 2 0 0 7", "s 0 1 1 0 0 0 7 0", "s 0 1 1 0 0 0", "c 0 1 1 0 0 0 7")

type Fate = Literal["won", "lost", "halted"]
PAST: Final = "out of range"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22g: {message}")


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
        case Leaf(None):
            return [1]
        case Leaf(value):
            return [0, value]
        case Draw(key, left, right):
            return [2, key, *written(left), *written(right)]


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str, place: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [place, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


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

    def text(self, answer: int) -> str:
        return " ".join([self.bits(), f"#{answer}", f"={self.end.value}", *(f"{k}:{b}" for k, b in self.end.route)])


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
    for part in ("src", "clients", "ca22g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca22g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca22g" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int]] = []
    selected: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(22)):
        rows = by_path(table(q))
        won = [r for r in rows if r.end.fate == "won"]
        routes = list(dict.fromkeys(r.end.route for r in won))
        seen["queries"] += 1
        seen["  without a success"] += not won
        seen["  with halted rows beside successes"] += bool(won) and any(r.end.fate == "halted" for r in rows)
        seen["  with one result at two answers"] += len({r.end.value for r in won}) < len(routes)
        for k in range(len(won) + 2):
            asked.append((q, k))
            selected.append(won[k].text(routes.index(won[k].end.route)) if k < len(won) else PAST)
    every = program.path.parent / "all.tix"
    ranked = [want if want == PAST else f"{want} @{k}" for (_, k), want in zip(asked, selected, strict=True)]
    for engine, wanted in (("s", selected), ("l", selected), ("b", ranked)):
        for (q, k), got, want in zip(asked, program.ask([q.text(engine, k) for q, k in asked], every), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, k)}: the program prints {got}; expected {want}")
    wrong = sum(got != want.split(" ")[0] and want != PAST for got, want in zip(program.ask([q.text("h", k) for q, k in asked], every), selected, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not wrong or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} requests, each number and two past the end, by selection, with the rank back, and in the list",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the selector by equal halves, at {wrong} numbers",
            f"refused: {len(MALFORMED)} malformed requests"]


# A comb: the keys 1 to `teeth` are drawn one after the other, and each succeeds at once if it is false. The last one fails if
# it is true. The other keys are never drawn. The first path has half of all rows, the next a quarter, and so on.
def comb(width: int, teeth: int) -> Query:
    tree: Tree = Leaf(None)
    for key in reversed(range(1, teeth + 1)):
        tree = Draw(key, Leaf(key), tree)
    return Query(teeth, tuple(range(width)), (), tree)


def comb_text(width: int, teeth: int, k: int) -> str:
    """The answer, worked out for this one tree"""
    for tooth in range(1, teeth + 1):
        size = 2 ** (width - tooth)
        if k < size:
            route = [(key, int(key < tooth)) for key in range(1, tooth + 1)]
            free = iter(f"{k:0{width - tooth}b}")
            row = "".join(str(dict(route)[key]) if 1 <= key <= tooth else next(free) for key in range(width))
            return " ".join([row, f"#{tooth - 1}", f"={tooth}", *(f"{a}:{b}" for a, b in route)])
        k -= size
    return PAST


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    k: int
    want: str


def loads(shapes: tuple[tuple[int, int], ...]) -> Iterator[Load]:
    for width, teeth in shapes:
        count = 2 ** width - 2 ** (width - teeth)
        for name, k in (("first", 0), ("last", count - 1), ("past", count)):
            yield Load(f"{width} keys, {teeth} drawn, {name}", comb(width, teeth), k, comb_text(width, teeth, k))


LISTED: Final = 14


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: paths compared, digits, and all functions of the solver that lists completions (CA15A.Solve,",
             "CA13H.Enumerate); for the list its own steps and the same solver",
             "request | s: paths | digits | solver | l: steps | solver"]
    for load in loads(((8, 2), (12, 2), (12, 6), (64, 2), (64, 16))):
        width, teeth = len(load.query.keys), load.query.fuel
        cells: list[str] = []
        for engine in "sl" if width <= LISTED else "s":
            answer, text = program.work(load.query.text(engine, load.k))
            if answer != load.want:
                fail(f"{load.name}: {answer}; expected {load.want}")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            if engine == "s":
                own = program.functions(text, "CA22G.Success")
                paths, digits = own["choose"], own["digit"]
                if solver or paths != (1 if load.k == 0 else teeth) or digits != (0 if load.want == PAST else width - (1 if load.k == 0 else teeth)):
                    fail(f"{load.name}: {paths} paths, {digits} digits, and the solver is entered {solver} times")
                cells += [str(paths), str(digits), str(solver)]
            else:
                steps = program.functions(text, "CA22G.Exact")["_'33'_"]
                if steps != load.k + 1:
                    fail(f"{load.name}: {steps} steps in the list; expected {load.k + 1}")
                cells += [str(steps), str(solver)]
        lines.append(" | ".join([load.name, *cells, *([] if width <= LISTED else ["not run"])]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"
REPEATS: Final = 100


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
    # Each selection is asked for `REPEATS` times in one process, a late one in the list once.
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for load in loads(((14, 2), (14, 8), (64, 2), (64, 16), (256, 2), (256, 16))):
        if load.want == PAST:
            continue
        for engine in "sl" if len(load.query.keys) <= LISTED else "s":
            times = REPEATS if engine == "s" or load.k == 0 else 1
            plan.append((load.name, engine, [load.query.text(engine, load.k)] * times, [load.want] * times))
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
