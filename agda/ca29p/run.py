#!/usr/bin/env python3
"""Step CA29P: which slice of x + y = t some rows are, with a comparison of numbers that doesn't count down. The programs
compiled, compared, counted and measured (doc/reports/REPORT-CA29P.md). Run by hand; the study's check covers agda/clients/CA29P and agda/test/refused/CA29P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29p/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29p/run.py record'                the same, but write agda/ca29p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29p/run.py memory'                live data, not timed
    python3 agda/ca29p/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected names come from all pairs within the bounds. Calls are counted by GHC (`-fhpc`) in a program of its own, built with
-O0. Times come from GHC's runtime, which tells the program's own time and that of collections apart from the start of the
process.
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
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29p" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29p: {message}")


@dataclass(frozen=True)
class Line:
    t: int                      # x + y = t, x up to b, y up to c
    b: int
    c: int


@dataclass(frozen=True)
class Query:
    line: Line
    rows: str                   # w whole, e ends, b one row bent, s one row short, x one row twice
    k: int = 0


@cache
def whole(line: Line) -> tuple[Pair, ...]:
    if line.b > 100:            # too many pairs to try
        return tuple((x, line.t - x) for x in range(min(line.b, line.t), max(line.t - line.c, 0) - 1, -1))
    return tuple((x, y) for x in range(line.b, -1, -1) for y in range(line.c + 1) if x + y == line.t)


def ends(line: Line) -> tuple[Pair, ...]:
    return tuple(v for v in ((line.t, 0), (0, line.t)) if v[0] <= line.b and v[1] <= line.c)


def given(q: Query) -> tuple[Pair, ...]:
    rows, k = whole(q.line), q.k
    match q.rows:
        case "w": return rows
        case "e": return ends(q.line)
        case "b": return (*rows[:k], *((x, y + 1) for x, y in rows[k:k + 1]), *rows[k + 1:])
        case "s": return (*rows[:k], *rows[k + 1:])
        case "x": return (*rows[:k + 1], *rows[k:])
        case _: fail(f"no rows {q.rows}")


def text(q: Query, engine: str) -> str:
    return f"{engine}{q.rows} {q.line.t} {q.line.b} {q.line.c} {q.k}"


def known(line: Line, rows: tuple[Pair, ...]) -> str:
    return "none" if not rows else "whole" if rows == whole(line) else "ends" if line.t and rows == ends(line) else "unknown"


@cache
def said(q: Query, engine: str) -> str:
    return str(len(given(q))) if engine == "r" else known(q.line, given(q))


def calls(line: Line, rows: tuple[Pair, ...]) -> int:
    """How often CA27L's comparison is entered: one more than the smaller number, up to the first difference."""
    def spent(other: tuple[Pair, ...]) -> int:
        n = 0
        for v, w in zip(rows, other):
            for x, u in zip(v, w):
                n += min(x, u) + 1
                if x != u:
                    return n
        return n
    return spent(whole(line)) + (spent(ends(line)) if rows != whole(line) and line.t else 0)


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca29p"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca29p", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca29p" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}(_\d+)?"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Line(t, b, c) for t in range(9) for b in range(6) for c in range(6)]
BIG: Final = 10 ** 30
MALFORMED: Final = ("fw 1 1 1", "zw 1 1 1 1", "fw 1 1 1 1 1", "f", "")


def full(t: int) -> Line:
    """A line with all of its t + 1 rows."""
    return Line(t, t, t)


def narrow(m: int) -> Line:
    """101 rows, whose numbers are about m."""
    return Line(2 * m, m + 50, m + 50)


def last(line: Line) -> int:
    return len(whole(line)) - 1


def compared(programs: Programs) -> list[str]:
    small = [Query(line, rows, k) for line in GRID for rows in "webxs" for k in (range(len(whole(line)) + 1) if rows in "bxs" else (0,))]
    work = [(q, engine) for q in small for engine in "ofdr"]
    large = [Query(line, rows, k) for line in (narrow(BIG), narrow(2 ** 64), full(1000)) for rows, k in (("w", 0), ("e", 0), ("b", 0), ("b", last(line)), ("s", 50), ("x", 50))]
    work += [(q, engine) for q in large for engine in "fdr"]
    got = programs.printed("usual", [text(*w) for w in work], programs.root / "c.tix")
    for (q, engine), line in zip(work, got, strict=True):
        if line != said(q, engine):
            fail(f"'{text(q, engine)}' prints {line!r} and not {said(q, engine)!r}")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    names = [said(q, "f") for q in small]
    wrong = [q for q in small if said(q, "f") == "unknown"]
    # A single test for "at most" in place of the comparison
    loose = sum(any(len(given(q)) == len(rows) and all(x <= u and y <= v for (x, y), (u, v) in zip(given(q), rows)) for rows in (whole(q.line), *([ends(q.line)] if q.line.t else [])))
                or any(len(given(q)) == len(rows) and all(x >= u and y >= v for (x, y), (u, v) in zip(given(q), rows)) for rows in (whole(q.line), *([ends(q.line)] if q.line.t else [])))
                for q in wrong)
    if not loose:
        fail("the grid doesn't notice a test for at most")
    return [f"compared: {len(work)} requests: {len(small)} small lists by CA27L's comparison, the builtin, CA28T's two tests and counting, and {len(large)} long or large ones without CA27L's",
            "  the small lines: targets 0 to 8, both bounds 0 to 5; the whole line, its ends, and every row changed, left out or doubled",
            "  of the small lists: " + ", ".join(f"{names.count(n)} {n}" for n in ("none", "ends", "whole", "unknown")),
            f"  one test for at most, in the one or the other direction, would take {loose} of the {len(wrong)} unknown ones"]


ENTERED: Final = {"numbers compared by counting down": ("CA27L.Insert", "d__is_"), "rows compared by CA27L": ("CA27L.Insert", "d_same'45'rows"), "rows compared here": ("CA29P.Recognise", "d_rows'63'_8")}   # the one with the comparison as its argument


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    work = [Query(full(1000), "w"), Query(full(1000), "b", last(full(1000))), Query(full(1000), "b", 0), Query(narrow(10_000), "w")]
    lines = ["entered: " + " / ".join(ENTERED), "request | rows | entered"]
    for q in work:
        for engine in "ofd":
            tix = programs.root / f"{text(q, engine).replace(' ', '-')}.tix"
            if programs.printed("counting", [text(q, engine)], tix) != [said(q, engine)]:
                fail(f"'{text(q, engine)}' prints something else")
            got = [programs.entered(tix.read_text(), *where) for where in ENTERED.values()]
            if got[0] != (calls(q.line, given(q)) if engine == "o" else 0):
                fail(f"{text(q, engine)}: {got}, and {calls(q.line, given(q))} calls expected")
            lines.append(f"{text(q, engine)} | {len(given(q))} | " + " / ".join(str(n) for n in got))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

ENGINES: Final = {"o": "CA27L's comparison", "f": "the builtin", "d": "CA28T's two tests", "r": "rows made and counted only"}
CASES: Final[dict[str, tuple[Query, dict[str, int]]]] = {
    "1,001 rows, target 1,000": (Query(full(1000), "w"), {"o": 20, "f": 500, "d": 500, "r": 500}),
    "10,001 rows, target 10,000": (Query(full(10_000), "w"), {"o": 1, "f": 50, "d": 50, "r": 50}),
    "100,001 rows, target 100,000": (Query(full(100_000), "w"), {"f": 5, "d": 5, "r": 5}),
    "10,001 rows, the last one wrong": (Query(full(10_000), "b", 10_000), {"o": 1, "f": 50, "d": 50}),
    "10,001 rows, the first one wrong": (Query(full(10_000), "b", 0), {"o": 50, "f": 50, "d": 50}),
    "101 rows, numbers about 1,000": (Query(narrow(1000), "w"), {"o": 100, "f": 5000, "d": 5000, "r": 5000}),
    "101 rows, numbers about 1,000,000": (Query(narrow(1_000_000), "w"), {"o": 1, "f": 5000, "d": 5000, "r": 5000}),
    "101 rows, numbers about 10^30": (Query(narrow(BIG), "w"), {"f": 5000, "d": 5000, "r": 5000})}
JOBS: Final[dict[str, tuple[Query, str, int]]] = {f"{case}: {ENGINES[engine]}": (q, engine, often) for case, (q, engines) in CASES.items() for engine, often in engines.items()}
TOO_LONG: Final = {"100,001 rows, target 100,000": Query(full(100_000), "w"), "101 rows, numbers about 1,000,000,000": Query(narrow(10 ** 9), "w")}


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
    print(f"measured: {len(JOBS)} requests, {rounds} times each, every output compared; none of these stopped or skipped")
    for name, q in TOO_LONG.items():
        try:
            run(program, q, "o", 1)
        except subprocess.TimeoutExpired:
            print(f"stopped after {TIME_LIMIT:.0f} s, tried once: {name}: {ENGINES['o']}")
        else:
            fail(f"{name} was meant to take too long")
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
