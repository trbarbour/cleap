#!/usr/bin/env python3
"""Step CA24H: the answers of x + y = t by arithmetic, compiled, compared, counted and measured
(doc/reports/REPORT-CA24H.md). Run by hand; the study's check covers agda/clients/CA24H and agda/test/refused/CA24H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24h/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24h/run.py record'                the same, but write agda/ca24h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24h/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24h/run.py memory'                live data, not timed
    python3 agda/ca24h/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from two draws, number by number, and know no rule. Calls are counted by GHC (`-fhpc`) in a program of
its own, built with -O0. Times come from GHC's runtime, which tells the program's own time and that of collections apart from
the start of the process.
"""
import csv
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
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca24h" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pairs = list[tuple[int, int]]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24h: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
fees: Final = landed("ca20m")


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    fuel: int


HUGE: Final = Query(1_000_000, 2_000_000, 2_000_000, 4_000_000)         # 1,000,001 pairs, too many to draw number by number


@cache
def solved(q: Query) -> tuple[str, Pairs]:
    """Status and pairs, in the order of the search: x first, each number from its bound down."""
    if q == HUGE:
        return "exhausted", [(x, q.t - x) for x in range(q.t, -1, -1)]
    found: Pairs = []
    complete = True
    for x, left, _ in fees.draws(q.b, q.fuel):
        for y, _, _ in fees.draws(q.c, left) if x is not None else [(None, 0, 0)]:
            if y is None:
                complete = False
            elif x + y == q.t:
                found.append((x, y))
    return "exhausted" if complete else "cut", found


DEMANDS: Final = {"1": lambda found: found[:1], "a": lambda found: found, "e": lambda found: found if len(found) < 2 else [found[0], found[-1]]}


NAMES: Final = {"1": "first", "a": "all", "e": "first and last"}


def text(q: Query, variant: str) -> str:
    return f"{variant} {q.t} {q.b} {q.c} {q.fuel}"


def expected(q: Query, demand: str, form: str) -> str:
    status, found = solved(q)
    pairs = DEMANDS[demand](found)
    numbers = f"{len(pairs)} {sum(x for x, _ in pairs)}"
    return {"n": numbers, "v": f"{numbers} {status}", "l": "".join(f"{x},{y} " for x, y in pairs) + status}[form]


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca24h"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca24h", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")

    def printed(self, name: str, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.root / name / "Main")], input="".join(r + "\n" for r in requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "LANG": "C.UTF-8", "HPCTIXFILE": str(counts)}, cwd=self.root)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        return done.stdout.splitlines()

    def entered(self, counts: str, module: str, function: str) -> int:
        """How often the function of that name in the generated module was entered, read as in step CA19H."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca24h" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


SMALL: Final = [Query(t, b, c, m) for t in range(9) for b in range(5) for c in range(5) for m in range(b + c + 2)]
LARGE: Final = [Query(t, b, c, m) for t, b, c in ((40, 60, 60), (41, 60, 60), (60, 60, 60), (90, 60, 60), (120, 60, 60), (121, 60, 60), (50, 60, 30), (50, 30, 60), (0, 60, 60))
                for m in sorted({max(b + c - t + k, 0) for k in (0, 1, 2)} | {b + c - 1, b + c})]
MALFORMED: Final = ("dan 1 1 1", "dax 1 1 1 1", "zan 1 1 1 1", "dzn 1 1 1 1", "dan 1 1 1 1 1", "da", "")
Fault = Callable[[Query, Pairs], Pairs]
FAULTS: Final[dict[str, Fault]] = {
    "always the pairs with a 0": lambda q, found: [v for v in found if 0 in v],
    "nothing at the partial fuel": lambda q, found: found if q.fuel + q.t != q.b + q.c + 1 or not q.t else [],
    "all at the partial fuel": lambda q, found: solved(Query(q.t, q.b, q.c, q.b + q.c))[1] if found else [],
    "target 0 as any other": lambda q, found: found if q.t or q.fuel > q.b + q.c else [],
    "the exchanged request": lambda q, found: [(y, x) for x, y in found[::-1]] if q.b == q.c else [(y, x) for x, y in found]}


def compared(programs: Programs) -> list[str]:
    cases = [*SMALL, *LARGE]
    work = [(text(q, e + d + f), expected(q, d, f)) for q in cases for e in ENGINES for d in DEMANDS for f in "lv"]
    work += [(text(HUGE, "d" + d + f), expected(HUGE, d, f)) for d, f in ("1l", "el", "an", "av")]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    partial = [q for q in SMALL if 0 < len(solved(q)[1]) < len(solved(Query(q.t, q.b, q.c, q.b + q.c))[1])]
    if any(q.fuel != q.b + q.c - q.t + 1 for q in partial):
        fail("a partial list at another fuel")
    if partial != [q for q in SMALL if q.t >= 2 and min(q.b, q.c) >= 1 and q.t <= max(q.b, q.c) and q.fuel == q.b + q.c - q.t + 1]:
        fail("the condition for a partial list is wrong")
    early = sum(solved(q)[0] == "cut" and solved(q)[1] == solved(Query(q.t, q.b, q.c, q.b + q.c))[1] != [] for q in SMALL)
    lines = [f"compared: {len(SMALL)} small queries and {len(LARGE)} larger ones, each with three engines and three demands, and one with 1,000,001 answers; {len(work)} requests",
             f"  of the small ones {len(partial)} have a part of their answers, all at the fuel b + c - t + 1; {early} have all of them before the search has ended"]
    for name, faulty in FAULTS.items():
        wrong = sum(faulty(q, solved(q)[1]) != solved(q)[1] for q in SMALL)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty list, {name}: wrong for {wrong} of {len(SMALL)}")
    return lines


FULL: Final = Query(60, 60, 60, 120)
COUNTED: Final = [FULL, Query(60, 60, 60, 61), Query(61, 60, 60, 120), Query(0, 60, 60, 120), Query(120, 60, 60, 120), Query(121, 60, 60, 120), Query(50, 60, 30, 90), Query(50, 30, 60, 90)]
ENTERED: Final = {"d": ("CA24H.Even", "d_down"), "h": ("CA23M.Client", "du_plain"), "r": ("Kics.Runtime", "du_search")}


def counted(programs: Programs) -> list[str]:
    """How many steps or nodes each request enters. Each request is a process of its own."""
    def one(request: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        counts = tix.read_text()
        return "\n".join(printed), {e: programs.entered(counts, *where) for e, where in ENTERED.items()}

    requests = {(q, e, d, f): text(q, e + d + f) for q in COUNTED for e in ENGINES for d in DEMANDS for f in "nv"} | {(HUGE, "d", d, f): text(HUGE, "d" + d + f) for d in DEMANDS for f in "nv"}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    for (q, e, d, f), (said, got) in seen.items():
        if said != expected(q, d, f):
            fail(f"{text(q, e + d + f)} prints {said!r}")
        if any(n for other, n in got.items() if other != e):
            fail(f"{text(q, e + d + f)} enters another engine: {got}")
        if e == "d" and got["d"] > {"1": 1, "a": len(solved(q)[1]), "e": 0}[d]:
            fail(f"{text(q, e + d + f)}: too many steps: {got}")
        if e != "r" and got != seen[q, e, d, "n"][1]:
            fail(f"{text(q, e + d + f)}: the status makes work")
    lines = ["entered: for the arithmetic, pairs of the line; for the others, nodes; with the status after the stroke, where it differs", "t b c fuel | answers | demand | " + " | ".join(ENGINES.values())]
    for q in [*COUNTED, HUGE]:
        for d, name in NAMES.items():
            cells = [f"{seen[q, e, d, 'n'][1][e]}" + (f" / {seen[q, e, d, 'v'][1][e]}" if seen[q, e, d, 'v'][1] != seen[q, e, d, 'n'][1] else "") if (q, e, d, "n") in seen else "-" for e in ENGINES]
            lines.append(f"{q.t} {q.b} {q.c} {q.fuel} | {len(solved(q)[1])} | {name} | " + " | ".join(cells))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

ENGINES: Final = {"d": "**arithmetic**", "h": "search, one after the other", "r": "reference"}
TIMED: Final = {"61 answers": FULL, "the two ends, partial fuel": Query(60, 60, 60, 61), "one answer": Query(120, 60, 60, 120), "none": Query(121, 60, 60, 120), "1,000,001 answers": HUGE}
JOBS: Final = [(name, d, e) for name, q in TIMED.items() for d in DEMANDS for e in (ENGINES if q != HUGE else "d")]


def times(name: str, d: str, e: str) -> int:
    """Requests that are quick are repeated within one process."""
    return (3 if name.startswith("1,000,001") and d == "a" else 3000) if e == "d" else 10


def run(program: Path, q: Query, d: str, e: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    request = text(q, e + d + "v")
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input=(request + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        if done.returncode != 0 or done.stdout != (expected(q, d, "v") + "\n") * often:
            fail(f"'{request}' prints {done.stdout[:200]!r}")
        return {key: float(value) for key, value in re.findall(r'\("([^"]+)", "([\d.e+-]+)"\)', numbers.read_text())}


def measure(program: Path, rounds: int, raw: Path) -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {TIME_LIMIT:.0f} s, heap {MEMORY_LIMIT}; "
          f"one warm-up, then {rounds} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "often in one process", "own s", "collections s", "start s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for name, d, e in JOBS if turn % 2 else reversed(JOBS):
                got = run(program, TIMED[name], d, e, times(name, d, e))
                if turn:
                    table.writerow([turn, text(TIMED[name], e + d + "v"), times(name, d, e), got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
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
    for title, columns, scale in (("ms, collections included, median (range)", ("own s", "collections s"), 1000), ("allocated MB", ("allocated MB",), 1)):
        print(f"{title}\nquery | demand | " + " | ".join(ENGINES.values()))
        for name, q in TIMED.items():
            for d, asked in NAMES.items():
                print(f"{name}: {q.t}, {q.b}, {q.c}; {q.fuel} | {asked} | " + " | ".join(
                    spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[text(q, e + d + "v")]]) if e == "d" or q != HUGE else "-" for e in ENGINES))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found\nquery | demand | " + " | ".join(ENGINES.values()))
    for name, q in TIMED.items():
        for d, asked in NAMES.items():
            print(f"{name}: {q.t}, {q.b}, {q.c}; {q.fuel} | {asked} | " + " | ".join(
                f"{run(program, q, d, e, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}" if e == "d" or q != HUGE else "-" for e in ENGINES))


def main() -> None:
    sys.setrecursionlimit(100_000)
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
