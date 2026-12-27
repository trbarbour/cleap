#!/usr/bin/env python3
"""Step CA25M: the new answers of x + 2 y = t when fuel is added, compiled, compared, counted and measured
(doc/reports/REPORT-CA25M.md). Run by hand; the study's check covers agda/clients/CA25M and agda/test/refused/CA25M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25m/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25m/run.py record'                the same, but write agda/ca25m/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25m/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25m/run.py memory'                live data, not timed
    python3 agda/ca25m/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from two draws, number by number, and know no rule; for bounds above 1,000 from a price for each pair. Calls are counted by GHC (`-fhpc`) in a program of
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
RECORDED: Final = HERE / "ca25m" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pairs = list[tuple[int, int]]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25m: {message}")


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
    fuel: int                   # the answers for it were received
    grant: int
    times: int


@cache
def solved(t: int, b: int, c: int, fuel: int) -> tuple[str, tuple[tuple[int, int], ...]]:
    """Status and pairs of x + 2 y = t, in the order of the search: x first, each number from its bound down."""
    if t == b == 2 * c and t > 1000:                                    # too many to draw number by number: every y is a solution
        price = [c + y + (y < c) + (y > 0) for y in range(c + 1)]
        return "exhausted" if b + c <= fuel else "cut", tuple((t - 2 * y, y) for y in range(c + 1) if price[y] <= fuel)
    found: list[tuple[int, int]] = []
    complete = True
    for x, left, _ in fees.draws(b, fuel):
        for y, _, _ in fees.draws(c, left) if x is not None else [(None, 0, 0)]:
            if y is None:
                complete = False
            elif x + 2 * y == t:
                found.append((x, y))
    return "exhausted" if complete else "cut", tuple(found)


@cache
def updates(q: Query) -> list[tuple[str, Pairs]]:
    """What each grant brings: the answers of the search with that fuel that were not among the earlier ones."""
    replies = []
    before = set(solved(q.t, q.b, q.c, q.fuel)[1])
    for i in range(1, q.times + 1):
        status, found = solved(q.t, q.b, q.c, q.fuel + i * q.grant)
        replies.append((status, [v for v in found if v not in before]))
        before |= set(found)
    return replies


def text(q: Query, variant: str) -> str:
    return f"{variant} {q.t} {q.b} {q.c} {q.fuel} {q.grant} {q.times}"


def expected(q: Query, form: str) -> str:
    replies = updates(q)
    if form == "l":
        return "".join("".join(f"{x},{y} " for x, y in found) + status + ";" for status, found in replies)
    return f"{len(replies)} {rows(q)} {sum(y for _, found in replies for _, y in found)} {replies[-1][0] if replies else 'cut'}"


def rows(q: Query) -> int:
    return sum(len(found) for _, found in updates(q))


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca25m"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca25m", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca25m" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


SMALL: Final = [Query(t, b, c, f, g, k) for t in range(8) for b in range(5) for c in range(5) for f in range(b + c + 2) for g, k in ((0, 2), (1, 4), (2, 3), (3, 1), (9, 1))]
LARGE: Final = [Query(t, b, c, f, g, k) for t, b, c in ((60, 60, 30), (61, 60, 30), (45, 30, 30), (50, 60, 15), (59, 0, 30), (120, 60, 30))
                for f in (0, 30, 45, 59, 60, 61, 89) for g, k in ((1, 1), (7, 5), (30, 2))]
MALFORMED: Final = ("nl 1 1 1 1 1", "zl 1 1 1 1 1 1", "nz 1 1 1 1 1 1", "nl 1 1 1 1 1 1 1", "n", "")
Fault = Callable[[Query], list[tuple[str, Pairs]]]
FAULTS: Final[dict[str, Fault]] = {
    "one new answer for each unit": lambda q: [(s, found[:q.grant]) for s, found in updates(q)],
    "nothing after an empty update": lambda q: [(s, found if all(earlier for _, earlier in updates(q)[:i]) else []) for i, (s, found) in enumerate(updates(q))],
    "the status changes only with an answer": lambda q: [(s if found else solved(q.t, q.b, q.c, q.fuel)[0], found) for s, found in updates(q)],
    "all answers again": lambda q: [(s, list(solved(q.t, q.b, q.c, q.fuel + (i + 1) * q.grant)[1])) for i, (s, _) in enumerate(updates(q))]}


def compared(programs: Programs) -> list[str]:
    work = [(text(q, e + f), expected(q, f)) for q in (*SMALL, *LARGE) for e in ENGINES for f in "lv"]
    work += [(text(q, e + "v"), expected(q, "v")) for q in TIMED.values() for e in engines(q)]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    single = [q for q in SMALL if (q.grant, q.times) == (1, 4)]
    steps = [(q, i, status, found) for q in single for i, (status, found) in enumerate(updates(q))]
    ends = sum(status == "exhausted" and not found and solved(q.t, q.b, q.c, q.fuel + i)[0] == "cut" for q, i, status, found in steps)
    empty = sum(status == "cut" and not found and len(solved(q.t, q.b, q.c, q.b + q.c)[1]) > len(solved(q.t, q.b, q.c, q.fuel + i + 1)[1]) > 0 for q, i, status, found in steps)
    lines = [f"compared: {len(SMALL)} small queries and {len(LARGE)} larger ones, each with three engines, and those that are timed; {len(work)} requests",
             f"  of {len(steps)} grants of one unit {sum(len(found) == 2 for *_, found in steps)} bring two answers, {empty} bring none although some came and more will come, and {ends} change the status alone"]
    if any(len(found) > 2 for *_, found in steps):
        fail("one unit brings three answers")
    for name, faulty in FAULTS.items():
        wrong = sum(faulty(q) != updates(q) for q in SMALL)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty client, {name}: wrong for {wrong} of {len(SMALL)}")
    return lines


ENTERED: Final = {"spans": ("CA13D.Threshold", "d_affordable"), "rows": ("CA13D.General", "d_pays"), "nodes": ("Kics.Runtime", "du_search")}


def counted(programs: Programs) -> list[str]:
    """How many spans are computed, rows made and nodes entered. Each request is a process of its own."""
    def one(request: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        counts = tix.read_text()
        return "\n".join(printed), {e: programs.entered(counts, *where) for e, where in ENTERED.items()}

    requests = {(name, e): text(q, e + "v") for name, q in TIMED.items() for e in engines(q)}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    lines = ["entered: spans computed / steps along their rows, with one at the end of each list; for the search, nodes", "query | new answers | " + " | ".join(ENGINES.values())]
    for name, q in TIMED.items():
        for e in engines(q):
            said, got = seen[name, e]
            if said != expected(q, "v"):
                fail(f"{text(q, e + 'v')} prints {said!r}")
            if (e == "s") != (got["nodes"] > 0):
                fail(f"{text(q, e + 'v')} enters another engine: {got}")
            if e == "n" and (got["spans"] > q.times + 1 or got["rows"] > rows(q) + q.times):
                fail(f"{text(q, e + 'v')}: too much work: {got}")
        lines.append(f"{name}: {text(q, '')[1:]} | {rows(q)} | " + " | ".join(
            "-" if e not in engines(q) else f"{seen[name, e][1]['nodes']}" if e == "s" else f"{seen[name, e][1]['spans']} / {seen[name, e][1]['rows']}" for e in ENGINES))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

ENGINES: Final = {"n": "**new answers alone**", "p": "whole prefix by arithmetic", "s": "whole prefix by search"}
TIMED: Final = {"every unit": Query(60, 60, 30, 30, 1, 60), "the last two of 31": Query(60, 60, 30, 60, 1, 1), "nothing new": Query(60, 60, 30, 70, 1, 1), "the status alone": Query(60, 60, 30, 89, 1, 1),
                "100 times 100 more": Query(20_000, 20_000, 10_000, 10_000, 100, 100), "one more after 900,000": Query(2_000_000, 2_000_000, 1_000_000, 1_900_000, 1, 1),
                "ten times one more after 900,000": Query(2_000_000, 2_000_000, 1_000_000, 1_900_000, 1, 10)}


def engines(q: Query) -> str:
    """The search has too many nodes for the larger queries."""
    return "nps" if q.t == 60 else "np"


JOBS: Final = [(name, e) for name, q in TIMED.items() for e in engines(q)]


def times(name: str, e: str) -> int:
    """Requests that are quick are repeated within one process."""
    q = TIMED[name]
    if e == "n":
        return 3000 if q.times < 20 else 100 if q.t == 60 else 20
    if e == "p":
        return (300 if q.times > 1 else 3000) if q.t == 60 else 1
    return 1 if q.times > 1 else 20


def run(program: Path, q: Query, e: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    request = text(q, e + "v")
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input=(request + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        if done.returncode != 0 or done.stdout != (expected(q, "v") + "\n") * often:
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
            for name, e in JOBS if turn % 2 else reversed(JOBS):
                got = run(program, TIMED[name], e, times(name, e))
                if turn:
                    table.writerow([turn, text(TIMED[name], e + "v"), times(name, e), got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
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
        print(f"{title}\nquery | " + " | ".join(ENGINES.values()))
        for name, q in TIMED.items():
            print(f"{name} | " + " | ".join(
                spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[text(q, e + "v")]]) if e in engines(q) else "-" for e in ENGINES))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found\nquery | " + " | ".join(ENGINES.values()))
    for name, q in TIMED.items():
        print(f"{name} | " + " | ".join(f"{run(program, q, e, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}" if e in engines(q) else "-" for e in ENGINES))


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
