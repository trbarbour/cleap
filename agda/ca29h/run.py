#!/usr/bin/env python3
"""Step CA29H: what two bounds save in one selection by number, compiled. What the selections print is compared with an
account that lists the assignments, follows each one and shares no code with them, and what the program does is counted and timed
(doc/reports/REPORT-CA29H.md).
Run by hand; the study's check covers agda/clients/CA29H and agda/test/refused/CA29H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29h/run.py record'         the same, but write agda/ca29h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca29h" / "recorded.txt"
MALFORMED: Final = ("b", "b 0", "b 0 1 1 0", "b 0 1 1 0 0", "b 0 1 2 0 0 0 7", "b 0 1 1 0 1 0 0 7", "b 0 1 1 0 0 2 0 0 7", "b 0 1 1 0 0 0 7 0", "q 0 1 1 0 0 0 7", "b 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29h: {message}")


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
    for part in ("src", "clients", "ca29h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca29h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca29h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

FIVE: Final = "hfscb"


def capped(k: int, open_keys: int) -> list[int]:
    return [min(k + 1, 2 ** n) for n in range(open_keys, -1, -1)]


def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int]] = []
    wanted: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(29)):
        rows = winners(q)
        seen["queries"] += 1
        seen["  without a success"] += not rows
        seen["  with a repeated key"] += len(set(q.keys)) < len(q.keys)
        seen["  with a requested key that was decided before"] += any(k in dict(q.given) for k in q.keys)
        seen["  with a success whose path skips an open requested key"] += any(set(q.keys) - {k for k, _ in q.given} - {k for k, _ in r.end.route} for r in rows)
        # Every success, the first number past them, and one far past them
        for k in (*range(len(rows) + 1), len(rows) + 100):
            asked.append((q, k))
            wanted.append(rows[k].text() if k < len(rows) else "none")
    every = program.path.parent / "all.tix"

    def ask(engine: str, some: list[tuple[Query, int]]) -> list[str]:
        return program.ask([q.text(engine, k) for q, k in some], every)

    for engine in FIVE:
        for (q, k), got, want in zip(asked, ask(engine, asked), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, k)}: the program prints {got}; expected {want}")
    for (q, k), got in zip(asked, ask("w", asked), strict=True):
        if got != " ".join(map(str, capped(k, len(set(q.keys) - set(dict(q.given)))))):
            fail(f"{q.text('w', k)}: the program prints {got}")
    # With the last requested key left out, some drawn key isn't requested. CA28H's way is the measure.
    less = [(Query(q.fuel, q.keys[:-1], q.given, q.tree), k) for q, k in asked if q.keys]
    first = ask("h", less)
    for engine in FIVE[1:]:
        if ask(engine, less) != first:
            fail(f"{engine} differs from CA28H's way without coverage")
    wrong = [sum(got != want for got, want in zip(ask(engine, asked), wanted, strict=True)) for engine in "xy"]
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(wrong) or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} numbers, two past the end of each query: CA28H's selection and the four of this step with the account, and the capped powers",
            f"compared: {len(less)} numbers with the last requested key left out: the five selections with each other",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: capped at the rank itself, at {wrong[0]} numbers; stopped when the rows reach the rank, at {wrong[1]}",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth
# leaf fails, or none. The drawn keys are the last ones, the last first, or the first ones, in order.

@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    query: Query
    k: int
    wants: Mapping[str, str]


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
    for family in (Family(256, 4, True), Family(256, 4, False), Family(256, 8, True), Family(256, 8, False), Family(256, 8, True, False), Family(256, 8, False, False)):
        n = family.successes()
        query = Query(family.drawn, tuple(range(family.width)), (), full(family.keys(), family.some_fail))
        for name, k in (("rank 0", 0), ("rank 1,000", 1000), ("in the middle", n // 2), ("the last", n - 1), ("one too many", n)):
            yield Load(f"{family.name()}, {name}", "e" + FIVE, query, k, {**dict.fromkeys(FIVE, family.success(k)), "e": str(family.paths())})


def counted(program: Program) -> list[str]:
    lines = ["what one request does. ends: ends of the search that were read; halving: paths looked at for a key's bit; added: numbers of paths added up",
             "or compared; widest: bits of the largest power of two; bits: of all powers of two that are made",
             "request | engine | ends | halving | added | widest | bits"]
    every = program.path.parent / "all.tix"
    for item in loads():
        for engine in item.engines:
            answer, text = program.work(item.query.text(engine, item.k))
            if answer != item.wants[engine]:
                fail(f"{item.name}, {engine}: {answer}; expected {item.wants[engine]}")
            if engine == "e":
                continue
            select, factors, here = (program.functions(text, module) for module in ("CA25F.Select", "CA28H.Factors", "CA29H.Bounded"))
            letter = "w" if engine in "cb" else "n"
            powers = [int(n) for n in program.ask([item.query.text(letter, item.k)], every)[0].split()]
            if powers != capped(item.k if letter == "w" else 2 ** item.query.fuel << len(item.query.keys), len(item.query.keys)):
                fail(f"{item.name}: the powers are {powers}")
            widths = [n.bit_length() for n in powers]
            lines.append(" | ".join([item.name, engine, *map(str, (factors["paths'45'by"], select["kept'45'one"], select["total"] + here["past"], max(widths), sum(widths)))]))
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
            plan.append((item.name, engine, [item.query.text(engine, item.k)] * REPEATED, [item.wants[engine]] * REPEATED))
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
