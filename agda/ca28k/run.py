#!/usr/bin/env python3
"""Step CA28K: is this row the answer number i of x + 2y = t under this fuel? The check compiled, compared, counted and
measured (doc/reports/REPORT-CA28K.md). Run by hand; the study's check covers agda/clients/CA28K and agda/test/refused/CA28K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28k/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28k/run.py record'                the same, but write agda/ca28k/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28k/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28k/run.py memory'                live data, not timed
    python3 agda/ca28k/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds and the price of each, put in order; for the larger lines each y is
tried alone. Calls are counted by GHC (`-fhpc`) in a program of its own, built with -O0. Times come from GHC's runtime, which
tells the program's own time and that of collections apart from the start of the process.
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
RECORDED: Final = HERE / "ca28k" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28k: {message}")


@dataclass(frozen=True)
class Line:
    t: int                      # x + 2y = t
    b: int
    c: int


@dataclass(frozen=True)
class Query:
    line: Line
    fuel: int
    i: int
    x: int = 0
    y: int = 0


def price(line: Line, v: Pair) -> int:
    """One unit for each number looked at above the one that is taken, and one more if that isn't 0."""
    return line.b - v[0] + (v[0] > 0) + line.c - v[1] + (v[1] > 0)


@cache
def solved(line: Line) -> tuple[Pair, ...]:
    """All payments, with the most ones first."""
    if line.b > 100:
        return tuple((line.t - 2 * y, y) for y in range(line.c + 1) if 0 <= line.t - 2 * y <= line.b)
    return tuple((x, y) for x in range(line.b, -1, -1) for y in range(line.c, -1, -1) if x + 2 * y == line.t)


@cache
def bought(line: Line, fuel: int) -> tuple[Pair, ...]:
    return tuple(v for v in solved(line) if price(line, v) <= fuel)


def text(q: Query, task: str) -> str:
    n = q.line
    return f"{task} {n.t} {n.b} {n.c} {q.fuel} {q.i} {q.x} {q.y}"


def said(q: Query, task: str) -> str:
    rows = bought(q.line, q.fuel)
    row, line = (q.x, q.y), q.line
    match task:
        case "k" if q.i < len(rows) and rows[q.i] == row:
            return "ok"
        case "k":                       # it is wrong; the first reason in the order of the tests
            fewest = next(y for y in range(line.t + 1) if line.t - 2 * y <= line.b)
            return "rank" if q.y != fewest + q.i else "sum" if q.x + 2 * q.y != line.t else "range" if q.x > line.b or q.y > line.c else "dear"
        case "a" | "s":
            return "ok" if q.i < len(rows) and rows[q.i] == row else "no"
        case "m":
            return str(max(0, len(rows) - q.i))
        case "r":
            return f"ok {max(0, len(rows) - q.i)}"
        case "w":                       # the row number x of the reply is there twice
            return f"{q.i + q.x + 1} rank" if q.i + q.x + 1 < len(rows) else "ok"
        case _:
            fail(f"no task {task}")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca28k"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca28k", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca28k" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Line(t, b, c) for b in range(6) for c in range(5) for t in range(b + 2 * c + 2)]
SMALL: Final = [Query(line, fuel, i, x, y) for line in GRID for fuel in range(line.b + line.c + 2) for i in range(len(bought(line, fuel)) + 2)
                for x in range(line.b + 2) for y in range(line.c + 2)]
REPLIES: Final = [Query(line, fuel, i, n) for line in GRID for fuel in range(line.b + line.c + 2) for i in range(len(bought(line, fuel)) + 2) for n in range(3)]
LONG: Final = Line(2_000_000, 2_000_000, 1_000_000)
MIDDLE: Final = Query(LONG, 3_000_000, 500_000, 1_000_000, 500_000)
MALFORMED: Final = ("k 1 1 1 1 1 1", "z 1 1 1 1 1 1 1", "k 1 1 1 1 1 1 1 1", "k", "")

Rule = Callable[[Query], bool]


def payment(q: Query) -> bool:
    return (q.x, q.y) in bought(q.line, q.fuel)


# Simpler checks. Each one takes a row that is not the answer with this number.
FAULTS: Final[dict[str, Rule]] = {
    "a payment within the fuel, whatever its number": payment,
    "a payment with this number, whatever it costs": lambda q: q.i < len(solved(q.line)) and solved(q.line)[q.i] == (q.x, q.y),
    "the number of coins taken for the row's number": lambda q: payment(q) and q.y == q.i}


def compared(programs: Programs) -> list[str]:
    work = [(q, task) for q in SMALL for task in "kas"] + [(q, task) for q in REPLIES for task in "rwm"]
    work += [(q, "k") for q in (MIDDLE, Query(LONG, 3_000_000, 500_001, 1_000_000, 500_000), Query(LONG, 2_000_000, 500_000, 1_000_000, 500_000))]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (q, task), line in zip(part, got, strict=True):
                if line != said(q, task):
                    fail(f"'{text(q, task)}' prints {line!r} and not {said(q, task)!r}")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    verdicts = [said(q, "k") for q in SMALL]
    lines = [f"compared: {len(work)} requests: {len(SMALL)} rows by the check, by the arithmetic list and by the generated search, {len(REPLIES)} replies made, checked, and with one row twice, and 3 rows of a long line",
             f"  the {len(GRID)} small lines: every fuel up to one more than both bounds, every number up to two past the end, every pair up to one past the bounds",
             "  verdicts: " + ", ".join(f"{name} {verdicts.count(name)}" for name in ("ok", "rank", "sum", "range", "dear"))]
    for name, rule in FAULTS.items():
        taken = sum(rule(q) and v != "ok" for q, v in zip(SMALL, verdicts))
        lost = sum(not rule(q) and v == "ok" for q, v in zip(SMALL, verdicts))
        if not taken:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty check, {name}: takes {taken} wrong rows and refuses {lost} right ones")
    return lines


ENTERED: Final = {"checks": ("CA28K.Check", "d_check"), "faults": ("CA28K.Check", "d_fault"), "spans": ("CA13D.Threshold", "d_affordable"), "cells": ("CA13D.General", "d_steps")}


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    line = Line(2000, 2000, 1000)
    work = [(Query(line, 3000, i, 2000 - 2 * i, i), task) for i in (0, 10, 1000) for task in "ka"] + [(Query(line, 3000, i), task) for i in (0, 990) for task in "rm"]
    lines = ["entered: checks of a row / spans computed / steps along a list of answers", "2000 with 2000 ones and 1000 twos, fuel 3000, 1001 answers: request | from number | entered"]
    names = {"k": "one row, checked", "a": "one row, looked up in the list", "r": "a reply, made and checked", "m": "a reply, only made"}
    for q, task in work:
        tix = programs.root / f"{text(q, task).replace(' ', '-')}.tix"
        if programs.printed("counting", [text(q, task)], tix) != [said(q, task)]:
            fail(f"'{text(q, task)}' prints something else")
        got = {e: programs.entered(tix.read_text(), *where) for e, where in ENTERED.items()}
        checks, rows = got["checks"] + got["faults"], len(bought(line, q.fuel)) - q.i
        # A whole reply takes one check more, for the row that would follow.
        if checks != {"k": 1, "a": 0, "r": rows + 1, "m": 0}[task] or (task == "k" and (got["spans"] or got["cells"])):
            fail(f"{text(q, task)}: {got}")
        lines.append(f"{names[task]} | {q.i} | {checks} / {got['spans']} / {got['cells']}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

SHORT: Final = Query(Line(60, 60, 30), 90, 15, 30, 15)
JOBS: Final[dict[str, tuple[Query, str, int]]] = {
    "one row at 500,000 of 1,000,001, checked": (MIDDLE, "k", 5000),
    "the same, looked up in the arithmetic list": (MIDDLE, "a", 3),
    "one row at 15 of 31, checked": (SHORT, "k", 5000),
    "the same, looked up in the arithmetic list of 31": (SHORT, "a", 2000),
    "the same, looked up in the generated search": (SHORT, "s", 1),
    "a reply of 100,001 rows from 900,000 on, only made": (Query(LONG, 3_000_000, 900_000), "m", 5),
    "the same, made and checked": (Query(LONG, 3_000_000, 900_000), "r", 3)}


def run(program: Path, q: Query, task: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    with tempfile.TemporaryDirectory() as name:
        rts = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{rts}", "--machine-readable", *options, "-RTS"], input=(text(q, task) + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        out = done.stdout.splitlines()
        if done.returncode != 0 or len(out) != often or set(out) != {said(q, task)}:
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
