#!/usr/bin/env python3
"""Step CA30P: building the first side once, and adding up its rows in three ways, compiled. What the selections print is compared
with an account that lists the assignments, follows each one and shares no code with them, and what the program does is counted and
timed (doc/reports/REPORT-CA30P.md).
Run by hand; the study's check covers agda/clients/CA30P and agda/test/refused/CA30P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30p/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30p/run.py record'         the same, but write agda/ca30p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30p/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca30p" / "recorded.txt"
MALFORMED: Final = ("p", "p 0", "p 0 1 1 0", "p 0 1 1 0 0", "p 0 1 2 0 0 0 7", "p 0 1 1 0 0 0 7 0", "q 0 1 1 0 0 3", "x 0 1 1 0 0 0 7",
                    "l 0 1 1 1 0 0 7", "l 12 0 1 1 0 0 0 7", "m 6 0 1 1 0 0", "n 3 0 1 1 0 0 0", "m")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30p: {message}")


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
    for part in ("src", "clients", "ca30p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca30p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca30p" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Kind:
    """One of the twelve selections of a copy"""
    once: bool
    adding: Literal["whole", "walked", "stopped"]
    capped: bool

    def number(self) -> int:
        return 6 * self.once + 2 * ("whole", "walked", "stopped").index(self.adding) + self.capped

    def name(self) -> str:
        return f"{'once' if self.once else 'twice'}, {self.adding}, {'capped' if self.capped else 'exact'}"


KINDS: Final = tuple(Kind(once, adding, capped) for once in (False, True) for adding in ("whole", "walked", "stopped") for capped in (False, True))


@dataclass(frozen=True)
class Engine:
    """An original, or a copy of it with one of the twelve kinds"""
    marks: bool
    kind: Kind | None

    def letter(self) -> str:
        return ("q" if self.marks else "p") if self.kind is None else f"{'m' if self.marks else 'l'} {self.kind.number()}"

    def name(self) -> str:
        return f"{'CA28H' if self.marks else 'CA25F'}, {'as it is' if self.kind is None else self.kind.name()}"


ENGINES: Final = tuple(Engine(marks, kind) for marks in (False, True) for kind in (None, *KINDS))


def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int]] = []
    wanted: list[str] = []
    sizes: list[int] = []
    seen = Counter[str]()
    for q in small(random.Random(30)):
        rows = winners(q)
        given = dict(q.given)
        seen["queries"] += 1
        seen["  without a success"] += not rows
        seen["  with a repeated key"] += len(set(q.keys)) < len(q.keys)
        seen["  with a requested key that was decided before"] += any(k in given for k in q.keys)
        # The rows with 0 for the first open requested key. The number just after them is the boundary.
        place = next((i for i, k in enumerate(q.keys) if k not in given), None)
        first = 0 if place is None else sum(r.row[place] == 0 for r in rows)
        seen["  with successes on both sides of the first open key"] += 0 < first < len(rows)
        seen["  with a success whose path skips an open requested key"] += any(set(q.keys) - given.keys() - {k for k, _ in r.end.route} for r in rows)
        # Every success, the first number past them, and one far past them
        for k in (*range(len(rows) + 1), len(rows) + 100):
            asked.append((q, k))
            wanted.append(rows[k].text() if k < len(rows) else "none")
            sizes.append(max((2 ** len(set(q.keys) - given.keys() - {key for key, _ in r.end.route}) for r in rows), default=0))
    every = program.path.parent / "all.tix"

    def ask(letter: str, some: list[tuple[Query, int]]) -> list[str]:
        return program.ask([q.text(letter, k) for q, k in some], every)

    for engine in ENGINES:
        for (q, k), got, want in zip(asked, ask(engine.letter(), asked), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine.letter(), k)}: the program prints {got}; expected {want}")
    for kind in (0, 1):
        for (q, k), got, size in zip(asked, ask(f"n {kind}", asked), sizes, strict=True):
            if int(got.split()[0]) != (min(size, k + 1) if kind else size):
                fail(f"{q.text(f'n {kind}', k)}: the program prints {got}")
    # With the last requested key left out, some drawn key isn't requested. CA25F's own selection is the measure.
    less = [(Query(q.fuel, q.keys[:-1], q.given, q.tree), k) for q, k in asked if q.keys]
    measure = ask("p", less)
    for engine in ENGINES[1:]:
        if ask(engine.letter(), less) != measure:
            fail(f"{engine.name()} differs from CA25F's own without coverage")
    wrong = [sum(got != want for got, want in zip(ask(letter, asked), wanted, strict=True)) for letter in "tu"]
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(wrong) or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} numbers, two past the end of each query: the two originals and the twelve selections of each copy with the account",
            f"compared: {len(less)} numbers with the last requested key left out: all of them with CA25F's own",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the second side is what isn't on the first, at {wrong[0]} numbers; the boundary on the wrong side, at {wrong[1]}",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth
# leaf fails, or none. The drawn keys are the last ones, the last first, or the first ones, in order.

@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    k: int
    want: str
    paths: int


def full(keys: tuple[int, ...], some_fail: bool, number: int = 0) -> Tree:
    if not keys:
        return Leaf(None if some_fail and number % 4 == 0 else number)
    return Draw(keys[0], full(keys[1:], some_fail, 2 * number), full(keys[1:], some_fail, 2 * number + 1))


@dataclass(frozen=True)
class Family:
    """The keys are requested in the order of their numbers. `drawn` of them are drawn: the last ones, last first, or the first ones, in order."""
    width: int
    drawn: int
    crossed: bool
    some_fail: bool = True

    def paths(self) -> int:
        return 3 << self.drawn - 2 if self.some_fail else 1 << self.drawn

    def name(self) -> str:
        return f"{self.width} keys, {self.paths()} successful paths, {'crossed' if self.crossed else 'matched'}{'' if self.some_fail else ', none fails'}"

    def keys(self) -> tuple[int, ...]:
        return tuple(range(self.width - 1, self.width - 1 - self.drawn, -1)) if self.crossed else tuple(range(self.drawn))

    def successes(self) -> int:
        return self.paths() << self.width - self.drawn

    def success(self, k: int) -> str:
        """By arithmetic. A leaf fails if the last two drawn keys are both 0. In the order of the request these two are next to each other."""
        free, quarter = self.width - self.drawn, 2 ** (self.drawn - 2)
        if k >= self.successes():
            return "none"
        if not self.some_fail:
            number = k
        elif self.crossed:
            number = k // (3 * quarter) << self.drawn | k % (3 * quarter) + quarter
        else:
            q = k >> free
            number = (q // 3 * 4 + q % 3 + 1) << free | k % 2 ** free
        row = f"{number:0{self.width}b}"
        bits = "".join(row[key] for key in self.keys())
        return " ".join([row, str(int(bits, 2)), *(f"{key}:{bit}" for key, bit in zip(self.keys(), bits, strict=True))])


def loads() -> Iterator[Load]:
    """No tree draws the first requested key, so each path has half of its rows on each side of it, and the middle is the boundary."""
    for family in (Family(256, 4, True), Family(256, 8, True), Family(256, 8, True, False)):
        n = family.successes()
        query = Query(family.drawn, tuple(range(family.width)), (), full(family.keys(), family.some_fail))
        for name, k in (("the first", 0), ("the last before the middle", n // 2 - 1), ("the middle", n // 2), ("past the end", n)):
            yield Load(f"{family.name()}, {name}", query, k, family.success(k), family.paths())


# Without the cap where the adding stops: CA29H did both, and its cap saved nothing.
SOME: Final = tuple(e for e in ENGINES if e.kind is None or not e.kind.capped or e.kind.adding == "whole")


def counted(program: Program) -> list[str]:
    lines = ["what one request does. halving: paths looked at to make a side; judged: paths whose rows are added up or compared, or only read;",
             "lookups: steps through the bits so far and the routes; path: bits of the largest number of rows of a path; side: bits of that of the",
             "first side of the first key, if it is added up whole",
             "request | selection | halving | judged | lookups | path | side"]
    every = program.path.parent / "all.tix"
    for item in loads():
        if (answer := program.ask([item.query.text("e", item.k)], every)[0]) != str(item.paths):
            fail(f"{item.name}: {answer} successful paths; expected {item.paths}")
        widths = [[int(n).bit_length() for n in program.ask([item.query.text(f"n {capped}", item.k)], every)[0].split()] for capped in (0, 1)]
        for engine in SOME:
            answer, text = program.work(item.query.text(engine.letter(), item.k))
            if answer != item.want:
                fail(f"{item.name}, {engine.name()}: {answer}; expected {item.want}")
            select, bounded, here, runtime = (program.functions(text, module) for module in ("CA25F.Select", "CA29H.Bounded", "CA30P.Shared", "Kics.Runtime"))
            path, side = widths[engine.kind is not None and engine.kind.capped]
            judged = select["total"] + bounded["past"] + here["walk"] + here["read'45'through"]
            whole = engine.kind is None or engine.kind.adding == "whole"
            lines.append(" | ".join([item.name, engine.name(), *map(str, (select["kept'45'one"], judged, runtime["decided"], path)), str(side) if whole else "-"]))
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
        if "before" not in item.name:
            plan += [(item.name, engine.name(), [item.query.text(engine.letter(), item.k)], [item.want]) for engine in SOME]
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "selection", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 25 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | selection | requests | elapsed ms: median (range) | allocated MB | live MB")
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
