#!/usr/bin/env python3
"""Step CA22I: how many assignments can still win, compiled. What is printed is compared with an account that lists the assignments,
follows each one and tries every row of a stopped block, and what the program does is counted and timed
(doc/reports/REPORT-CA22I.md). Run by hand; the study's check covers agda/clients/CA22I and agda/test/refused/CA22I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22i/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22i/run.py record'         the same, but write agda/ca22i/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22i/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca22i" / "recorded.txt"
MALFORMED: Final = ("b", "b 0 1", "b 0 1 0 0", "b 0 1 0 0 0", "b 0 1 0 0 0 0", "b 0 1 0 0 0 1 0 2", "b 0 1 0 0 0 1 0 1 2 0 0", "b 0 1 0 0 0 1 0 1 2 0 0", "b 0 1 0 0 0 1 0 1 2 1 0",
                    "b 0 1 0 0 0 1 0 1 0 0 3", "b 0 1 0 0 1 0 0 0 0", "b 0 1 0 0 0 0 0 9", "q 0 1 0 0 0 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22i: {message}")


@dataclass(frozen=True)
class Guard:
    """0 and 1 are bits, and 2 and more are the positions 0 and more of the block."""
    differ: bool
    left: int
    right: int

    def holds(self, row: tuple[int, ...]) -> bool:
        left, right = ((0, 1, *row)[t] for t in (self.left, self.right))
        return (left != right) == self.differ


@dataclass(frozen=True)
class Block:
    keys: tuple[int, ...]
    guards: tuple[Guard, ...]

    def passes(self, value: Mapping[int, int]) -> bool:
        return all(g.holds(tuple(value[k] for k in self.keys)) for g in self.guards)


@dataclass(frozen=True)
class Split:
    key: int
    left: "Plan"
    right: "Plan"


type Plan = Block | Split


def written(p: Plan) -> list[int]:
    match p:
        case Block(keys, guards):
            return [0, len(keys), *keys, len(guards), *(n for g in guards for n in (int(g.differ), g.left, g.right))]
        case Split(key, left, right):
            return [1, key, *written(left), *written(right)]


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    plan: Plan

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.plan)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: each assignment is followed on its own. Where one stops in a block, all rows of that block are tried.

def assignments(keys: tuple[int, ...], given: Mapping[int, int]) -> Iterator[dict[int, int]]:
    names = tuple(dict.fromkeys(keys))
    for bits in product((0, 1), repeat=len(names)):
        value = dict(zip(names, bits, strict=True))
        if all(value.get(k, b) == b for k, b in given.items()):
            yield {**given, **value}


@dataclass(frozen=True)
class Numbers:
    won: int
    waiting: int
    able: int                                       # waiting, and not in a block that no row can pass
    last: int

    def text(self, engine: str) -> str:
        return f"{self.won} {self.won + (self.waiting if engine == 'b' else self.able)} {'cut' if self.waiting else 'exhausted'}"


def numbers(q: Query) -> Numbers:
    given = dict(reversed(q.given))
    won = waiting = able = last = 0
    for value in assignments(q.keys, given):
        plan, known, fuel, stopped = q.plan, dict(given), q.fuel, False
        while isinstance(plan, Split):
            if plan.key not in known:
                if fuel == 0:
                    stopped = True
                    break
                fuel -= 1
                known[plan.key] = value[plan.key]
            plan = plan.right if value[plan.key] else plan.left
        can = stopped
        if isinstance(plan, Block):
            for key in plan.keys:
                if key not in known:
                    if fuel == 0:
                        stopped = True
                        can = any(plan.passes(row) for row in assignments(plan.keys, known))
                        break
                    fuel -= 1
                    known[key] = value[key]
        while isinstance(plan, Split):
            plan = plan.right if value[plan.key] else plan.left
        wins = plan.passes(value)
        won, waiting, able, last = won + (wins and not stopped), waiting + stopped, able + (stopped and can), last + wins
    return Numbers(won, waiting, able, last)


def names(p: Plan) -> frozenset[int]:
    return frozenset(p.keys) if isinstance(p, Block) else frozenset((p.key,)) | names(p.left) | names(p.right)


def small(rng: random.Random) -> Iterator[Query]:
    def plan(depth: int) -> Plan:
        if depth == 0 or rng.random() < .3:
            keys = tuple(rng.randrange(5) for _ in range(rng.randrange(5)))
            return Block(keys, tuple(Guard(rng.random() < .5, rng.randrange(len(keys) + 2), rng.randrange(len(keys) + 2)) for _ in range(rng.randrange(4))))
        return Split(rng.randrange(5), plan(depth - 1), plan(depth - 1))

    words = ((0, 1, 2, 3, 4), (3, 1, 4, 0, 2), (0, 1, 0, 2, 3, 3, 4), (1, 0, 2))
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((3, 0), (4, 1), (3, 1)))
    for _ in range(300):
        p = plan(2)
        for keys, given in product(words, presets):
            if names(p) <= set(keys) | {k for k, _ in given}:
                yield from (Query(fuel, keys, given, p) for fuel in range(7))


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
    for part in ("src", "clients", "ca22i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca22i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca22i" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(22)))
    want = [numbers(q) for q in asked]
    every = program.path.parent / "all.tix"
    for engine in "bc":
        for q, got, expected in zip(asked, program.ask([q.text(engine) for q in asked], every), want, strict=True):
            if got != expected.text(engine):
                fail(f"{q.text(engine)}: the program prints {got}; expected {expected.text(engine)}")
    if any(not n.won <= n.last <= n.won + n.able for n in want):
        fail("an interval without the final number")
    wrong = sum(int(got) < n.last for got, n in zip(program.ask([q.text("x") for q in asked], every), want, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    cut = [n for n in want if n.waiting]
    seen = {"stopped somewhere": len(cut), "  and the checks lower the upper number": sum(n.able < n.waiting for n in cut),
            "  and the checked upper number is the final one": sum(n.won + n.able == n.last for n in cut), "  and the basic one is": sum(n.won + n.waiting == n.last for n in cut),
            "  and no row can win any more": sum(n.won + n.able == 0 for n in cut)}
    if not wrong or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} requests, both intervals and the status; the final number lies in each",
            *(f"  {name}: {amount}" for name, amount in seen.items()),
            f"noticed: a block given up as soon as one row fails, at {wrong} requests",
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    want: Numbers


def loads() -> Iterator[Load]:
    def load(name: str, width: int, fuel: int, guards: tuple[Guard, ...], want: tuple[int, int, int, int]) -> Load:
        keys = tuple(range(width))
        return Load(name, Query(fuel, keys, (), Block(keys, guards)), Numbers(*want))

    never = (Guard(True, 2, 13), Guard(False, 2, 13))
    always = (Guard(False, 2, 2),)
    alike = tuple(Guard(False, k + 2, k + 3) for k in range(11))
    for name, guards, last in (("no row can win", never, 0), ("every row wins", always, 4096), ("two rows win", alike, 2)):
        for fuel in (0, 6, 11):
            able = 0 if last == 0 else 4096 if last == 4096 else 2 * 2 ** (12 - fuel) if fuel else 4096
            yield load(f"{name}, {fuel} of 12 paid", 12, fuel, guards, (0, 4096, able, last))
        yield load(f"{name}, all paid", 12, 12, guards, (last, 0, 0, last))


SOLVER: Final = ("CA13H.Store", "CA13H.Enumerate", "CA15A.Translate", "CA15A.Solve", "CA19A.Compile", "CA19B.Told")
SEARCH: Final = ("Kics.Runtime", "CA14C.Program", "CA20C.Ends")


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: all functions of the solver (" + ", ".join(SOLVER) + "), and all functions of the search (" + ", ".join(SEARCH) + ")",
             "request | basic: interval | search | solver | checked: interval | search | solver"]
    for load in loads():
        cells: list[str] = []
        for engine in "bc":
            answer, text = program.work(load.query.text(engine))
            if answer != load.want.text(engine):
                fail(f"{load.name}: {answer}; expected {load.want.text(engine)}")
            search, solver = (sum(sum(program.functions(text, module).values()) for module in modules) for modules in (SEARCH, SOLVER))
            if (engine == "b" or not load.want.waiting) and solver:
                fail(f"{load.name}: the solver is entered {solver} times")
            cells += [" to ".join(answer.split(" ")[:2]), str(search), str(solver)]
        lines.append(" | ".join([load.name, *cells]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"
REPEATS: Final = 5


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
    for load in loads():
        plan += [(load.name, engine, [load.query.text(engine)] * REPEATS, [load.want.text(engine)] * REPEATS) for engine in "bc"]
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
