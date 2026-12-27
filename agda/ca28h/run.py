#!/usr/bin/env python3
"""Step CA28H: what repeated scans and first counts cost in selecting by number, compiled. What the four selections print is
compared with an account that lists the assignments, follows each one and shares no code with them, and what the program does is
counted and timed (doc/reports/REPORT-CA28H.md).
Run by hand; the study's check covers agda/clients/CA28H and agda/test/refused/CA28H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28h/run.py record'         the same, but write agda/ca28h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
RECORDED: Final = HERE / "ca28h" / "recorded.txt"
MALFORMED: Final = ("o", "o 0", "o 0 1 1 0", "o 0 1 1 0 0", "o 0 1 2 0 0 0 7", "o 0 1 1 0 1 0 0 7", "o 0 1 1 0 0 2 0 0 7", "o 0 1 1 0 0 0 7 0", "q 0 1 1 0 0 0 7", "o 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28h: {message}")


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
    for part in ("src", "clients", "ca28h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca28h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca28h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def counts(rows: list[Listed], k: int) -> str:
    if k >= len(rows):
        return f"none {len(rows)}"
    row = rows[k].row
    return " ".join([rows[k].bits(), *(str(sum(r.row[:n] == row[:n] for r in rows)) for n in range(len(row) + 1))])


FOUR: Final = "ocmb"


def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int]] = []
    wanted: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(28)):
        rows = winners(q)
        seen["queries"] += 1
        seen["  whose successes stand in another order than their paths"] += rows != by_path(rows)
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

    for engine in FOUR:
        for (q, k), got, want in zip(asked, ask(engine, asked), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, k)}: the program prints {got}; expected {want}")
    twice = sum(got != want for got, want in zip(ask("y", asked), wanted, strict=True))
    # The other shortcut is right for covered requests. So here the last key is left out, and CA25F's way is the measure.
    less = [(Query(q.fuel, q.keys[:-1], q.given, q.tree), k) for q, k in asked if q.keys]
    first = ask("o", less)
    for engine in FOUR[1:]:
        if ask(engine, less) != first:
            fail(f"{engine} differs from CA25F's way without coverage")
    draws, covered_draws = sum(a != b for a, b in zip(ask("x", less), first, strict=True)), sum(a != b for a, b in zip(ask("x", asked), wanted, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not twice or not draws or covered_draws or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} numbers, two past the end of each query: the four selections with the account",
            f"compared: {len(less)} numbers with the last requested key left out: the four selections with each other",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: a repeated key marked as open again, at {twice} numbers; a power dropped for each drawn key, at {draws} numbers with a key left out, and at none if all are requested",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth
# leaf fails. The drawn keys are the last ones, the last first, or the first ones, in order.

@dataclass(frozen=True)
class Load:
    name: str
    engines: str
    query: Query
    k: int
    wants: Mapping[str, str]


def full(keys: tuple[int, ...], number: int = 0) -> Tree:
    if not keys:
        return Leaf(number if number % 4 else None)
    return Draw(keys[0], full(keys[1:], 2 * number), full(keys[1:], 2 * number + 1))


def load(name: str, width: int, drawn: tuple[int, ...], *, agree: bool = False, times: int = 1, past: int = 0) -> Load:
    """The last success, or a number past it. Each key is requested `times` times, one round of all keys after the other."""
    query = Query(len(drawn), tuple(range(width)) * times, (), full(drawn))
    total, ones = 3 * 2 ** (width - 2), 2 ** len(drawn) - 1
    row = "none" if past else " ".join(["1" * width * times, str(ones), *(f"{n}:1" for n in drawn)])
    paths = 3 * 2 ** (len(drawn) - 2)
    return Load(name, "ei" + FOUR + ("p" if agree else ""), query, total - 1 + past, {**dict.fromkeys(FOUR + "p", row), "e": str(paths), "i": f"{paths} {width}"})


def loads() -> Iterator[Load]:
    def crossed(width: int, draws: int) -> tuple[int, ...]:
        return tuple(range(width - 1, width - 1 - draws, -1))

    for width in (16, 64, 256):
        yield load(f"{width} keys, 12 successful paths, crossed", width, crossed(width, 4))
        yield load(f"{width} keys, 12 successful paths, matched", width, tuple(range(4)), agree=True)
    yield load("64 keys, 768 successful paths, crossed", 64, crossed(64, 10))
    yield load("64 keys, 768 successful paths, matched", 64, tuple(range(10)), agree=True)
    yield load("64 keys, each requested twice, 12 successful paths, crossed", 64, crossed(64, 4), times=2)
    yield load("256 keys, 12 successful paths, crossed, one too many", 256, crossed(256, 4), past=1)


def counted(program: Program) -> list[str]:
    lines = ["what one request does. scans: digits of keys compared (sameID), and how many of them before any selection (those of `e`) are taken off;",
             "lookups: decided, less those of `e`; marks: nodes of the index passed (member and put); halving: paths looked at for a key's bit (kept-one)",
             "request | engine | scans | lookups | marks | halving"]
    for item in loads():
        base: tuple[int, int] | None = None
        for engine in item.engines:
            answer, text = program.work(item.query.text(engine, item.k))
            if answer != item.wants[engine]:
                fail(f"{item.name}, {engine}: {answer}; expected {item.wants[engine]}")
            runtime, select = program.functions(text, "Kics.Runtime"), program.functions(text, "CA25F.Select")
            here = runtime["sameID"], runtime["decided"]
            base = base or here
            marks = program.functions(text, "CA22H.Exact")["member"] + program.functions(text, "CA22H.Index")["put"]
            lines.append(" | ".join([item.name, engine, *map(str, (here[0] - base[0], here[1] - base[1], marks, select["kept'45'one"]))]))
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
