#!/usr/bin/env python3
"""Step CA11H: the change-making query compiled on CA10J's four engines, compared with accounts that share no code with it,
and measured (doc/reports/REPORT-CA11H.md). Run by hand; the study's check covers agda/clients/CA11H and
agda/test/refused/CA11H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11h/run.py check'                       a minute and a half
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11h/run.py measure <samples> <raw.csv>'  the check first

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run and what is recorded of it are step CA10F's (agda/ca10f/run.py).
"""
import csv
import importlib.util
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)


class Sample(Protocol):
    """What CA10F's `run` returns; that module is loaded above, where a type checker can't follow."""
    output: str
    elapsed: float
    cpu: float
    allocated: float
    live: float
    held: float


def run(program: Path, request: str, options: tuple[str, ...] = ()) -> Sample | None:
    sample: Sample | None = f.run(program, request, options)
    return sample


ENGINES: Final = {"ls": "list, strict", "lw": "list, waiting", "ts": "trie, strict", "tw": "trie, waiting"}
LOOPS: Final = "dd"
Query = Literal["t", "l"]
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11h: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The first account: which pairs there are. It solves the equation for x and draws nothing.

def solutions(t: int, b: int, c: int) -> list[Pair]:
    return sorted(((t - 2 * y, y) for y in range(c + 1) if 0 <= t - 2 * y <= b), reverse=True)


# ---------------------------------------------------------------------------------------------------------------------
# The second account, for cuts: a path to a pair costs the open choices on it, and a budget keeps the paths that it can
# pay for. The search ends if it can pay for every path, and not only for those that lead to an answer.

def price(m: int, x: int) -> int:
    """The open choices before x in a draw from m down to 0; the last one decides both 1 and 0."""
    return m if x == 0 else m - x + 1


def paths(query: Query, t: int, b: int, c: int) -> list[tuple[int, Pair | None]]:
    """Every path in the order of the search: its cost, and its pair or None if the guard rejects it."""
    ones, twos = range(b, -1, -1), range(c, -1, -1)
    if query == "t":
        return [(price(b, x) + price(c, y), (x, y) if x + 2 * y == t else None) for x in ones for y in twos]
    found: list[tuple[int, Pair | None]] = []
    for g in ones:                                      # the guard's own count
        for y in twos:
            cost = price(b, g) + price(c, y)
            found += [(cost + price(b, x), (x, y)) for x in ones] if g + 2 * y == t else [(cost, None)]
    return found


def predicted(query: Query, t: int, b: int, c: int, fuel: int) -> tuple[str, list[Pair]]:
    every = paths(query, t, b, c)
    status = "exhausted" if all(cost <= fuel for cost, _ in every) else "cut"
    return status, [pair for cost, pair in every if pair is not None and cost <= fuel]


def enough(query: Query, t: int, b: int, c: int) -> int:
    return max(cost for cost, _ in paths(query, t, b, c))


def met(t: int, b: int, c: int, fuel: int, until_first: bool) -> list[int]:
    """What the search of `change` meets: choices opened, choices followed; answers, failures, cuts. The guard reads y a
    second time, and a pair that is returned is read once more in both fields."""
    opened = followed = returned = failed = stopped = 0

    def done() -> list[int]:
        return [opened, followed, returned, failed, stopped]

    for x in range(b, -1, -1):
        if x > 0 or b == 0:
            if b and b - x >= fuel:
                stopped += 1
                return done()
            opened += b > 0
        left = fuel - price(b, x)
        for y in range(c, -1, -1):
            if y > 0 or c == 0:
                if c and c - y >= left:
                    stopped += 1
                    break
                opened += c > 0
            followed += price(c, y)
            if x + 2 * y == t:
                followed += price(b, x) + price(c, y)
                returned += 1
                if until_first:
                    return done()
            else:
                failed += 1
    return done()


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

@dataclass(frozen=True)
class Case:
    query: Query
    t: int
    b: int
    c: int
    fuel: int

    def request(self, engine: str, demand: str) -> str:
        return f"{engine}{self.query}{demand} {self.t} {self.b} {self.c} {self.fuel}"


def expected(case: Case, demand: str) -> str:
    if demand in "cb":
        return " ".join(map(str, met(case.t, case.b, case.c, case.fuel, demand == "b"))) + "\n"
    status, found = predicted(case.query, case.t, case.b, case.c, case.fuel)
    match demand:
        case "r":
            return str(f.rendered(status, found))
        case "v":
            return str(f.totals(status, found))
        case "1":
            return f"({found[0][0]},{found[0][1]})\n" if found else "none\n"
        case "s":
            return f"{status}\n"
    fail(f"no demand '{demand}'")


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> Path:
    for part in ("src", "clients", "ca11h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca11h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def prints(program: Path, request: str, want: str) -> None:
    sample = run(program, request)
    if sample is None:
        fail(f"'{request}' was stopped by a limit")
    if sample.output != want:
        fail(f"'{request}' prints {sample.output[:200]!r}; expected {want[:200]!r}")


def check(program: Path) -> None:
    work: list[tuple[str, str]] = []
    vectors = [[part.strip() for part in line.split("|")] for line in (HERE / "ca11h" / "vectors.txt").read_text().splitlines()
               if not line.startswith("#")]
    if not vectors:
        fail("vectors.txt is empty")
    for request, want in vectors:
        query, rest = request.split(" ", 1)
        work += [(f"{engine}{query}r {rest}", want + "\n") for engine in ENGINES]
    instances = [(t, b, c) for b in range(4) for c in range(4) for t in range(b + 2 * c + 2)]
    queries: tuple[Query, ...] = ("t", "l")
    cases = [Case(query, t, b, c, fuel) for query in queries for t, b, c in instances for fuel in range(enough(query, t, b, c) + 2)]
    cases += [Case("t", t, 40, 20, fuel) for t in (0, 1, 40, 79, 80, 81) for fuel in (0, 1, 30, 59, 60, 61)]
    for t, b, c in instances:           # the two accounts agree when nothing is cut
        if predicted("t", t, b, c, b + c) != ("exhausted", solutions(t, b, c)):
            fail(f"the accounts differ at {t} {b} {c}")
    for case in cases:
        work += [(case.request(engine, demand), expected(case, demand)) for demand in "rv1s" for engine in ENGINES]
        if case.query == "t":
            work += [(case.request("ls", demand), expected(case, demand)) for demand in "cb"]
            if case.fuel >= case.b + case.c:
                work += [(case.request(LOOPS, demand), expected(case, demand)) for demand in "rv1s"]
    refused = ["", "lstr", "lstr 1 1 1", "lstr 1 1 1 ", "lstr 1 1 1 1 1", "xxtr 1 1 1 1", "lsxr 1 1 1 1", "lstx 1 1 1 1", "ddlr 1 1 1 1", "ddtc 1 1 1 1"]
    work += [(request, "not a request\n") for request in refused]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda item: prints(program, *item), work))
    print(f"check: {len(work)} runs printed what was expected: {len(vectors)} requests written by hand and {len(cases)} cases of the "
          f"two accounts, on {len(ENGINES)} searches; the counts, the loops, and {len(refused)} malformed requests")
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA11H").glob("*.hs"))
    if own != ["Counts", "Direct", "Program", "Workload"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: {len(list(code.rglob('*.hs')))} modules, of this step {', '.join(own)}, and no proof")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

# The size n stands for the bounds b = 2n and c = n: (2n + 1)(n + 1) paths, and 4n is the greatest target.
KINDS: Final[dict[str, Callable[[int], int]]] = {"feasible": lambda n: 2 * n, "impossible": lambda n: 4 * n + 1, "sparse": lambda n: 0, "early": lambda n: 4 * n}


def points() -> list[tuple[str, Case, str]]:
    found = [(kind, Case("t", target(n), 2 * n, n, 3 * n), demand)
             for kind, target in KINDS.items() for n in (30, 60) for demand in ("v", "1", "s")]
    found += [("feasible", Case("t", 2 * n, 2 * n, n, 3 * n), "v") for n in (8, 15)]
    found += [("feasible", Case("t", 120, 120, 60, 180), "r")]
    found += [("feasible, cut", Case("t", 120, 120, 60, fuel), demand) for fuel in (0, 90, 179) for demand in ("v", "s")]
    return found


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, samples: int, raw: Path) -> None:
    todo = points()
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    revision = subprocess.run(["git", "-C", str(HERE), "describe", "--always", "--dirty"], capture_output=True, text=True).stdout.strip()
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; revision {revision}")
    print(f"limits: {f.TIME_LIMIT:.0f} s, heap {f.MEMORY_LIMIT}; one warm-up, then {samples} rounds, the engines interleaved")
    print("kind | t b c fuel | opened | followed | answers | failures | cuts | the same up to the first answer")
    for kind, case in dict.fromkeys((kind, case) for kind, case, _ in todo):
        whole, first = (met(case.t, case.b, case.c, case.fuel, until) for until in (False, True))
        prints(program, case.request("ls", "c"), " ".join(map(str, whole)) + "\n")
        prints(program, case.request("ls", "b"), " ".join(map(str, first)) + "\n")
        print(f"{kind} | {case.t} {case.b} {case.c} {case.fuel} | {' | '.join(map(str, whole))} | {' '.join(map(str, first))}")
    engines = [*ENGINES, LOOPS]
    runs = [(kind, case, demand, engine) for kind, case, demand in todo for engine in engines
            if engine != LOOPS or case.fuel >= case.b + case.c]
    want = {(case, demand): expected(case, demand) for _, case, demand in todo}
    taken: dict[tuple[Case, str, str], list[Sample]] = {(case, demand, engine): [] for _, case, demand, engine in runs}
    idle: list[Sample] = []
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "engine", "query and demand", "t", "b", "c", "fuel", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):             # the first round is a warm-up
            for item in [None, *(runs if turn % 2 else runs[::-1])]:            # None: refused at once, so starting and stopping
                request = item[1].request(item[3], item[2]) if item else "-"
                sample = run(program, request)
                if sample is None:
                    fail(f"'{request}' was stopped by a limit")
                if sample.output != (want[item[1], item[2]] if item else "not a request\n"):
                    fail(f"'{request}' prints {sample.output[:200]!r}")
                if turn:
                    label: list[str | int] = ["-"] * 6
                    if item:
                        _, case, demand, engine = item
                        label = [engine, case.query + demand, case.t, case.b, case.c, case.fuel]
                        taken[case, demand, engine].append(sample)
                    else:
                        idle.append(sample)
                    table.writerow([turn, *label, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"start and stop: {spread([1000 * s.elapsed for s in idle])} ms, {statistics.median(s.allocated for s in idle):.2f} MB allocated")
    print("kind | t b c fuel | demand | engine | elapsed ms: median (range) | cpu ms: median (range) | allocated MB | "
          "peak live MB, in an untimed run with frequent collections")
    for kind, case, demand, engine in runs:
        seen = run(program, case.request(engine, demand), f.OFTEN)
        some = taken[case, demand, engine]
        print(f"{kind} | {case.t} {case.b} {case.c} {case.fuel} | {demand} | {ENGINES.get(engine, 'nested loops')} | {spread([1000 * s.elapsed for s in some])} | "
              f"{spread([1000 * s.cpu for s in some])} | {statistics.median(s.allocated for s in some):.2f} | {f'{seen.live:.2f}' if seen else 'stopped'}")


def main() -> None:
    match sys.argv[1:]:
        case ["check"]:
            samples, raw = 0, Path()
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, or `measure` with <samples, at least 5> <raw.csv>")
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        check(program)
        if samples:
            measure(program, samples, raw)


if __name__ == "__main__":
    main()
