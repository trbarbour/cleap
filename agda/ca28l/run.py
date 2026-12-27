#!/usr/bin/env python3
"""Step CA28L: the least fuel that gives k solutions of x (e + 1) + y (m + 1) = t. The rule compiled, compared, counted
and measured (doc/reports/REPORT-CA28L.md). Run by hand; the study's check covers agda/clients/CA28L and agda/test/refused/CA28L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28l/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28l/run.py record'                the same, but write agda/ca28l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28l/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28l/run.py memory'                live data, not timed
    python3 agda/ca28l/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds: the price of each, sorted. The searches are run at every fuel, and
the first fuel with k answers is compared as well. Calls are counted by GHC (`-fhpc`) in a program of its own, built with
-O0. Times come from GHC's runtime, which tells the program's own time and that of collections apart from the start of the
process.
"""
import csv
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28l" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28l: {message}")


@dataclass(frozen=True)
class Line:
    a: int                      # a x + d y = t, x up to b, y up to c
    d: int
    t: int
    b: int
    c: int


@dataclass(frozen=True)
class Query:
    line: Line
    k: int
    g: int = 0


def price(line: Line, v: Pair) -> int:
    """One unit for each number looked at above the one that is taken, and one more if that isn't 0."""
    return line.b - v[0] + (v[0] > 0) + line.c - v[1] + (v[1] > 0)


@cache
def solved(line: Line) -> tuple[Pair, ...]:
    """All solutions, with the most of the first coin first."""
    if line.b > 100:
        return tuple((x, (line.t - line.a * x) // line.d) for x in range(min(line.b, line.t // line.a), -1, -1)
                     if (line.t - line.a * x) % line.d == 0 and (line.t - line.a * x) // line.d <= line.c)
    return tuple((x, y) for x in range(line.b, -1, -1) for y in range(line.c, -1, -1) if line.a * x + line.d * y == line.t)


@cache
def prices(line: Line) -> tuple[int, ...]:
    return tuple(price(line, v) for v in solved(line))


@cache
def cheapest(line: Line) -> tuple[int, ...]:
    """The least fuel for no solution, for one, for two, and so on."""
    return (0, *sorted(prices(line)))


def text(q: Query, task: str) -> str:
    n = q.line
    return f"{task} {n.a - 1} {n.d - 1} {n.t} {n.b} {n.c} {q.k} {q.g}"


def said(q: Query, task: str) -> str:
    """What is printed, without the spaces at the end."""
    line = q.line
    fuels = cheapest(line)
    match task:
        case "l" | "b" | "w":
            return " ".join(str(fuels[k]) if k < len(fuels) else "-" for k in range(q.k, q.k + q.g + 1))
        case "o":                       # the first solution, the two steps less 1, and the number less 1
            both, found = math.gcd(line.a, line.d), solved(line)
            return f"{found[0][0]} {found[0][1]} {line.d // both - 1} {line.a // both - 1} {len(found) - 1}" if found else "none"
        case "e":
            return f"{len(fuels) - 1} {fuels[-1]} {line.b + line.c}"
        case "s":
            return f"{sum(p <= q.k for p in prices(line))} {int(line.b + line.c <= q.k)}"
        case _:
            fail(f"no task {task}")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca28l"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca28l", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")

    def printed(self, name: str, requests: list[str], ticks: Path) -> list[str]:
        ticks.unlink(missing_ok=True)
        done = subprocess.run([str(self.root / name / "Main")], input="".join(r + "\n" for r in requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "LANG": "C.UTF-8", "HPCTIXFILE": str(ticks)}, cwd=self.root)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        return done.stdout.splitlines()

    def entered(self, ticks: str, module: str, function: str) -> int:
        """How often the function of that name in the generated module was entered, read as in step CA19H."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca28l" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Line(a, d, t, b, c) for a in range(1, 6) for d in range(1, 6) for b in range(5) for c in range(5) for t in range(16)]
# The four generated queries, and the plain draws for 4 and 6
SEARCHED: Final = [Line(a, d, t, b, c) for a, d in ((1, 2), (2, 3), (3, 2), (1, 1), (4, 6)) for b in range(5) for c in range(5) for t in range(a * b + d * c + 1)]
LONG: Final = Line(2, 3, 3_000_000, 1_500_000, 1_000_000)
TURNED: Final = Line(3, 2, 3_000_000, 1_000_000, 1_500_000)
EQUAL: Final = Line(1, 1, 1_000_000, 1_000_000, 1_000_000)
WIDE: Final = Line(1000, 1001, 100_100_000, 200_000, 200_000)
# Bounds of more than 64 bits, too long to list: what `l` and `b` print for these k and up, worked out by hand
HUGE: Final = 2 ** 65
LARGE: Final = {Query(Line(1, 1, HUGE, HUGE, 0), 0, 2): "0 1 -", Query(Line(1, 1, HUGE, HUGE, HUGE), 0, 3): f"0 {HUGE + 1} {HUGE + 1} {HUGE + 2}"}
MALFORMED: Final = ("l 1 1 1 1 1 1", "z 1 1 1 1 1 1 1", "l 1 1 1 1 1 1 1 1", "l", "")

# Simpler rules for the k-th solution, k from 1 on
FAULTS: Final[dict[str, Callable[[Line, int], int]]] = {
    "the price of the k-th solution in the order of the search": lambda line, k: prices(line)[k - 1],
    "the least price, and one more unit for each further solution": lambda line, k: min(prices(line)) + k - 1,
    "for equal worths, too, the prices from the cheaper end on": lambda line, k: prices(line)[k - 1] if prices(line)[0] <= prices(line)[-1] else prices(line)[-k]}


def compared(programs: Programs) -> list[str]:
    work = [(Query(line, 0, line.b + line.c + 2), task) for line in GRID for task in "olbwe"]
    work += [(Query(line, fuel), "s") for line in SEARCHED for fuel in range(line.b + line.c + 2)]
    work += [(Query(line, k, 1), "l") for line in (LONG, TURNED, EQUAL, WIDE) for k in (0, 1, 2, 50, 100, len(solved(line)) - 1, len(solved(line)))]
    parts = [work[j::4] for j in range(4)]
    counts: dict[Line, list[int]] = {}
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (q, task), line in zip(part, got, strict=True):
                if line.rstrip() != said(q, task):
                    fail(f"'{text(q, task)}' prints {line!r} and not {said(q, task)!r}")
                if task == "s":
                    counts.setdefault(q.line, [-1] * (q.line.b + q.line.c + 2))[q.k] = int(line.split()[0])
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    large = [(text(q, task), wanted) for q, wanted in LARGE.items() for task in "lb"]
    for (request, wanted), line in zip(large, programs.printed("usual", [request for request, _ in large], programs.root / "h.tix"), strict=True):
        if line.rstrip() != wanted:
            fail(f"'{request}' prints {line!r} and not {wanted!r}")
    # From the searches alone: the first fuel at which there are k answers
    for line, per_fuel in counts.items():
        if any(next(g for g, n in enumerate(per_fuel) if n >= k) != f for k, f in enumerate(cheapest(line))):
            fail(f"the searches give other fuels for {line}")
    some = [line for line in GRID if solved(line)]
    shared = sum(len(set(prices(line))) < len(prices(line)) for line in some)
    early = sum(cheapest(line)[-1] < line.b + line.c for line in some)
    lines = [f"compared: {len(work)} requests: {len(GRID)} lines, each prepared, by the rule, by halving, by the list, and its end, and {sum(map(len, counts.values()))} searches",
             f"  and {len(large)} requests with bounds of more than 64 bits, by the rule and by halving",
             "  the lines: both worths 1 to 5, both bounds 0 to 4, targets 0 to 15, and every k up to more than there can be",
             f"  {len(some)} of them have solutions, {sum(len(solved(line)) for line in some)} together; in {shared} two of them come at the same fuel, and in {early} the last one comes before the search ends",
             f"  the searches: {len(counts)} lines at every fuel up to one more than both bounds, and the first fuel with k answers agrees for every k"]
    for name, rule in FAULTS.items():
        pairs = [(rule(line, k), cheapest(line)[k]) for line in some for k in range(1, len(solved(line)) + 1)]
        less, more = sum(r < f for r, f in pairs), sum(r > f for r, f in pairs)
        if not less + more:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a simpler rule, {name}: too little {less} times, too much {more} times, of {len(pairs)}")
    return lines


ENTERED: Final = {"steps": ("CA25L.Enumerate", "d_exact"), "firsts": ("CA25L.Enumerate", "d_look"), "listed": ("CA26S.Line", "d_stretch"), "points": ("CA26S.Line", "d_point"), "prices": ("CA24G.Price", "d_price"), "counts": ("CA26S.Line", "d_counted")}


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    line = Line(2, 3, 6000, 3000, 2000)
    work = [(Query(line, 500, g), task) for g in (0, 99) for task in "lbw"] + [(Query(WIDE, 50, g), "l") for g in (0, 49)] + [(Query(EQUAL, 5), "l")]
    lines = ["entered: tests for the step / tests for the first solution / steps along the list / points / prices / counts", "request | fuels asked for | entered"]
    names = {"l": "the rule", "b": "halving", "w": "by the list"}
    for q, task in work:
        tix = programs.root / f"{text(q, task).replace(' ', '-')}.tix"
        if [out.rstrip() for out in programs.printed("counting", [text(q, task)], tix)] != [said(q, task)]:
            fail(f"'{text(q, task)}' prints something else")
        got = {e: programs.entered(tix.read_text(), *where) for e, where in ENTERED.items()}
        if task == "l" and (got["points"] != q.g + 1 or got["prices"] != q.g + 1 or got["counts"]):
            fail(f"{text(q, task)}: {got}")
        lines.append(f"{names[task]}, {q.line.a} and {q.line.d}, {len(solved(q.line))} solutions | {q.g + 1} | " + " / ".join(str(n) for n in got.values()))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

SHORT: Final = Line(1, 2, 60, 60, 30)
JOBS: Final[dict[str, tuple[Query, str, int]]] = {
    "2 and 3, 500,001 solutions: the search for the line only": (Query(LONG, 250_000), "o", 5000),
    "the line and the least fuel for 250,000": (Query(LONG, 250_000), "l", 5000),
    "the same by halving": (Query(LONG, 250_000), "b", 500),
    "the same by the list": (Query(LONG, 250_000), "w", 3),
    "the line and 1,001 fuels, for 250,000 and up": (Query(LONG, 250_000, 1000), "l", 50),
    "1,000 and 1,001, 101 solutions: the search for the line only": (Query(WIDE, 50), "o", 200),
    "the line and the least fuel for 50": (Query(WIDE, 50), "l", 200),
    "1 and 2, 31 solutions: the line and the least fuel for 16": (Query(SHORT, 16), "l", 5000),
    "the generated search once, with that fuel": (Query(SHORT, 47), "s", 1)}


def run(program: Path, q: Query, task: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    with tempfile.TemporaryDirectory() as name:
        rts = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{rts}", "--machine-readable", *options, "-RTS"], input=(text(q, task) + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        out = done.stdout.splitlines()
        if done.returncode != 0 or len(out) != often or {line.rstrip() for line in out} != {said(q, task)}:
            fail(f"'{text(q, task)}' prints {done.stdout[:200]!r}")
        return {key: float(value) for key, value in re.findall(r'\("([^"]+)", "([\d.e+-]+)"\)', rts.read_text())}


def measure(program: Path, rounds: int, raw: Path) -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {TIME_LIMIT:.0f} s, heap {MEMORY_LIMIT}; "
          f"one warm-up, then {rounds} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "often in one process", "own s", "collections s", "start s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for q, task, often in JOBS.values() if turn % 2 else reversed(JOBS.values()):
                got = run(program, q, task, often)
                if turn:
                    table.writerow([turn, text(q, task), often, got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
    print(f"measured: {len(JOBS)} requests, {rounds} times each, every output compared; none stopped or skipped")
    table_of(raw)


def spread(values: list[float]) -> str:
    middle = statistics.median(values)
    digits = 0 if middle >= 100 else 1 if middle >= 10 else 2 if middle >= 0.1 else 4
    return f"{middle:,.{digits}f} ({min(values):,.{digits}f}-{max(values):,.{digits}f})"


def table_of(raw: Path) -> None:
    """From the raw samples alone. All figures are for one request."""
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | ms, collections included, median (range) | allocated MB")
    for name, (q, task, _) in JOBS.items():
        rows = groups[text(q, task)]
        cells = (spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in rows])
                 for columns, scale in ((("own s", "collections s"), 1000), (("allocated MB",), 1)))
        print(f"{name} | " + " | ".join(cells))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found")
    for name, (q, task, _) in JOBS.items():
        print(f"{name} | {run(program, q, task, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}", flush=True)


def main() -> None:
    rounds, raw, command = 0, Path(), ""
    match sys.argv[1:]:
        case ["check" | "record" | "memory" as command]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure" as command, number, file] if number.isdigit() and int(number) >= 7:
            rounds, raw = int(number), Path(file).resolve()
        case _:
            sys.exit(__doc__)
    if shutil.which("agda") is None:
        fail("needs `agda` of the study's pin on the PATH")
    with tempfile.TemporaryDirectory() as name:
        programs = Programs(Path(name))
        usual = programs.root / "usual" / "Main"
        if command in ("check", "record"):
            with ThreadPoolExecutor(2) as pool:
                list(pool.map(programs.build, ("usual", "counting")))
            report = "\n".join([*compared(programs), *counted(programs)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
            return
        programs.build("usual")
        if command == "measure":
            measure(usual, rounds, raw)
        else:
            memory(usual)


if __name__ == "__main__":
    main()
