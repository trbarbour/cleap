#!/usr/bin/env python3
"""Step CA26S: how many payments a fuel buys, without a walk along the line, compiled, compared, counted and measured
(doc/reports/REPORT-CA26S.md). Run by hand; the study's check covers agda/clients/CA26S and agda/test/refused/CA26S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26s/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26s/run.py record'                the same, but write agda/ca26s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26s/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26s/run.py memory'                live data, not timed
    python3 agda/ca26s/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds and the price of each; they know no step and no first solution. For
the larger lines each x is tried alone. Calls are counted by GHC (`-fhpc`) in a program of its own, built with -O0. Times
come from GHC's runtime, which tells the program's own time and that of collections apart from the start of the process.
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
from bisect import bisect_right
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca26s" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26s: {message}")


@dataclass(frozen=True)
class Line:
    a: int                      # the worths, the first one drawn first
    d: int
    t: int
    b: int
    c: int


@dataclass(frozen=True)
class Query:
    line: Line
    fuel: int
    grant: int = 0
    more: int = 0

    def fuels(self) -> list[int]:
        return [self.fuel + i * self.grant for i in range(self.more + 1)]


def price(line: Line, v: Pair) -> int:
    """One unit for each number looked at above the one that is taken, and one more if that isn't 0."""
    return line.b - v[0] + (v[0] > 0) + line.c - v[1] + (v[1] > 0)


@cache
def solved(line: Line) -> tuple[Pair, ...]:
    """All payments, with the most of the first coin first."""
    if line.b > 100:
        return tuple((x, (line.t - line.a * x) // line.d) for x in range(line.b, -1, -1)
                     if line.a * x <= line.t and (line.t - line.a * x) % line.d == 0 and (line.t - line.a * x) // line.d <= line.c)
    return tuple((x, y) for x in range(line.b, -1, -1) for y in range(line.c, -1, -1) if line.a * x + line.d * y == line.t)


@cache
def priced(line: Line) -> tuple[int, ...]:
    return tuple(sorted(price(line, v) for v in solved(line)))


def counts(q: Query) -> list[int]:
    return [bisect_right(priced(q.line), fuel) for fuel in q.fuels()]


def bought(q: Query, fuel: int) -> list[Pair]:
    return [v for v in solved(q.line) if price(q.line, v) <= fuel]


def text(q: Query, task: str) -> str:
    n = q.line
    return f"{task} {n.a - 1} {n.d - 1} {n.t} {n.b} {n.c} {q.fuel} {q.grant} {q.more}"


def numbers(line: Line) -> str:
    """What the first search has to find, read from the solutions without bounds on the second coin."""
    period = next(k for k in range(1, line.d + 1) if k * line.a % line.d == 0)
    found = solved(line)
    # The first solution of the free line may lie above c; then none within the bounds exists, since y only rises.
    return f"{found[0][0]} {found[0][1]} {period - 1} {period * line.a // line.d - 1} {len(found) - 1} " if found else "none"


def tests(line: Line) -> tuple[int, int]:
    """How many tests the first search makes: for the step, and for the first solution."""
    period = next(k for k in range(1, line.d + 1) if k * line.a % line.d == 0)
    top = min(line.b, line.t // line.a)
    start = next((top - x + 1 for x in range(top, max(-1, top - period), -1) if (line.t - line.a * x) % line.d == 0), min(top + 1, period))
    return min(period, line.d - 1), start


def update_fits(q: Query, printed: str) -> bool:
    """Each update makes the new answers from the old ones, and brings nothing that was there."""
    parts = printed.split(";")
    if len(parts) != q.more + 1 or parts[-1]:
        return False
    for old, new, said in zip(q.fuels(), q.fuels()[1:], parts):
        before, after = bought(q, old), bought(q, new)
        kind, _, rest = said.partition(" ")
        lists = [[(int(x), int(y)) for x, y in (p.split(",") for p in piece.split())] for piece in rest.split("/")]
        if kind == "behind" and len(lists) == 1:
            if before + lists[0] != after or (q.line.a >= q.line.d and solved(q.line)):       # with no solution at all it is always this one
                return False
        elif kind == "ahead" and len(lists) == 1:
            if lists[0] + before != after or q.line.a <= q.line.d:
                return False
        elif kind == "parts" and len(lists) == 3 and q.line.a == q.line.d:
            everything = solved(q.line)
            ends = (everything[0], everything[-1])
            if any(v in before for piece in lists for v in piece) or sorted(before + sum(lists, []), reverse=True) != after:
                return False
            if any(v != ends[0] for v in lists[0]) or any(v in ends for v in lists[1]) or any(v != ends[1] for v in lists[2]):
                return False
        else:
            return False
    return True


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca26s"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca26s", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca26s" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Line(a, d, t, b, c) for a in range(1, 7) for d in range(1, 7) for b in (0, 1, 2, 5, 8) for c in (0, 1, 3, 8) for t in range(a * b + d * c + 2)]
SMALL: Final = [Query(line, 0, 1, line.b + line.c + 1) for line in GRID]
BIG: Final = [Query(line, 0, max(1, (line.b + line.c) // 9), 10) for line in (
    Line(2, 3, 1200, 600, 400), Line(3, 2, 1200, 400, 600), Line(1, 1, 500, 500, 500), Line(7, 7, 2100, 300, 200), Line(40, 60, 24000, 500, 500),
    Line(60, 40, 24000, 500, 390), Line(101, 103, 90000, 800, 900), Line(12, 18, 5555, 500, 500))]
MALFORMED: Final = ("c 1 1 1 1 1 1 1", "z 1 1 1 1 1 1 1 1", "c 1 1 1 1 1 1 1 1 1", "c", "")

Rule = Callable[[Line, int], int]


def ends_like_the_rest(line: Line, fuel: int) -> int:
    return sum(line.b + line.c - x - y + 2 <= fuel for x, y in solved(line))


def whole_step(line: Line, fuel: int) -> int:
    first = solved(line)[:1]
    return sum(price(line, v) <= fuel and (first[0][0] - v[0]) % line.d == 0 for v in solved(line))


FAULTS: Final[dict[str, Rule]] = {
    "the ends priced like the points between": ends_like_the_rest,
    "the second worth as the step": whole_step,
    "one solution counted as two ends": lambda line, fuel: bisect_right(priced(line), fuel) * (2 if len(solved(line)) == 1 else 1),
    "a front, also if the price falls": lambda line, fuel: next((i for i, v in enumerate(solved(line)) if price(line, v) > fuel), len(solved(line)))}


def compared(programs: Programs) -> list[str]:
    work = [(q, task) for q in SMALL for task in "ocwpdu"] + [(q, task) for q in (*BIG, *TIMED_LINES) for task in "ocwp"] + [(q, "u") for q in BIG]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (q, task), line in zip(part, got, strict=True):
                right = update_fits(q, line) if task == "u" else line == (numbers(q.line) if task == "o" else "".join(f"{n} " for n in counts(q)))
                if not right:
                    fail(f"'{text(q, task)}' prints {line[:300]!r}")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    sizes = [len(solved(line)) for line in GRID]
    ties = sum(len(set(priced(line))) < len(priced(line)) for line in GRID)
    lines = [f"compared: {len(work)} requests, for {len(GRID)} small lines at every fuel up to one more than both bounds ({sum(q.more + 1 for q in SMALL)} counts by each of four ways), and {len(BIG) + len(TIMED_LINES)} larger ones",
             f"  of the small lines {sizes.count(0)} are empty, {sizes.count(1)} have one solution and {ties} have a tie; {sum(line.a == line.d for line in GRID)} have equal coins"]
    for name, rule in FAULTS.items():
        wrong = sum(any(rule(q.line, fuel) != n for fuel, n in zip(q.fuels(), counts(q))) for q in SMALL)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty rule, {name}: wrong for {wrong} lines")
    return lines


ENTERED: Final = {"step": ("CA25L.Enumerate", "d_exact"), "start": ("CA25L.Enumerate", "du_makes"), "counts": ("CA26S.Line", "d_counted"), "points": ("CA26S.Line", "d_point"), "walked": ("CA25L.Enumerate", "d_go")}


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    def one(work: tuple[Query, str]) -> dict[str, int]:
        q, task = work
        tix = programs.root / f"{text(q, task).replace(' ', '-')}.tix"
        if programs.printed("counting", [text(q, task)], tix) != [numbers(q.line) if task == "o" else "".join(f"{n} " for n in counts(q))]:
            fail(f"'{text(q, task)}' prints something else")
        ticks = tix.read_text()
        return {e: programs.entered(ticks, *where) for e, where in ENTERED.items()}

    work = [(q, task) for q in (*BIG, *TIMED_LINES) for task in ("ocwp" if len(solved(q.line)) < 10_000 else "oc")]
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(work, pool.map(one, work), strict=True))
    lines = ["entered: tests for the step / tests for the first solution / points made / steps of the walk", "coins; target; bounds | solutions | fuels | first search alone | with a count for each fuel | with a walk along CA25L's list | along the prepared points"]
    for q in (*BIG, *TIMED_LINES):
        step, start = tests(q.line)
        cells = []
        for task in "ocwp":
            if (q, task) not in seen:
                cells.append("-")
                continue
            got = seen[q, task]
            if (got["step"], got["start"]) != (step, start) and task != "w":
                fail(f"{text(q, task)}: {got}; expected {step} and {start} tests")
            if task in "oc" and (got["walked"] or got["points"] > 2 * got["counts"] or got["counts"] != (q.more + 1 if task == "c" else 0)):
                fail(f"{text(q, task)}: the line was walked, or a count made more than two points: {got}")
            cells.append(f"{got['step']} / {got['start']} / {got['points']} / {got['walked']}")
        n = q.line
        lines.append(f"{n.a}, {n.d}; {n.t}; {n.b}, {n.c} | {len(solved(n))} | {q.more + 1} | " + " | ".join(cells))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

LONG: Final = Line(2, 3, 1_200_000, 600_000, 400_000)
LINES: Final = {"2 and 3": LONG, "3 and 2": Line(3, 2, 1_200_000, 400_000, 600_000), "1 and 1": Line(1, 1, 200_000, 200_000, 200_000),
                "600 and 1,000": Line(600, 1000, 120_000_000, 200_000, 120_000), "1,000 and 1,001": Line(1000, 1001, 1_001_999_999, 1_002_000, 1_001_000),
                "100,000 and 100,001": Line(100_000, 100_001, 1_010_009_999_999, 10_100_100, 10_100_000)}


def middle(line: Line) -> int:
    found = priced(line)
    return found[len(found) // 2]


TIMED_LINES: Final = [Query(line, middle(line), 1, 10) for line in LINES.values()]
JOBS: Final[dict[tuple[str, str], tuple[Query, str, int]]] = {}
for _name, _line in LINES.items():
    _slow = max(_line.d // 1000, 1)
    JOBS[_name, "the first search"] = (Query(_line, middle(_line)), "o", max(2000 // (20 * _slow if _slow > 1 else 1), 5))
    JOBS[_name, "with 1 count"] = (Query(_line, middle(_line)), "c", max(2000 // (20 * _slow if _slow > 1 else 1), 5))
    JOBS[_name, "with 1,001 counts"] = (Query(_line, middle(_line), 1, 1000), "c", 5)
    JOBS[_name, "with 1 walk of the points"] = (Query(_line, middle(_line)), "p", 5)
    JOBS[_name, "CA25L's list, 1 walk"] = (Query(_line, middle(_line)), "w", 5 if _slow == 1 else 1)
COLUMNS: Final = ("the first search", "with 1 count", "with 1,001 counts", "with 1 walk of the points", "CA25L's list, 1 walk")


def run(program: Path, q: Query, task: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    wanted = numbers(q.line) if task == "o" else "".join(f"{n} " for n in counts(q))
    with tempfile.TemporaryDirectory() as name:
        said = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{said}", "--machine-readable", *options, "-RTS"], input=(text(q, task) + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        if done.returncode != 0 or done.stdout != (wanted + "\n") * often:
            fail(f"'{text(q, task)}' prints {done.stdout[:200]!r}")
        return {key: float(value) for key, value in re.findall(r'\("([^"]+)", "([\d.e+-]+)"\)', said.read_text())}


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
    for title, columns, scale in (("ms, collections included, median (range)", ("own s", "collections s"), 1000), ("allocated MB", ("allocated MB",), 1)):
        print(f"{title}\ncoins | solutions | " + " | ".join(COLUMNS))
        for name, line in LINES.items():
            cells = [groups[text(q, task)] for q, task, _ in (JOBS[name, column] for column in COLUMNS)]
            print(f"{name} | {len(solved(line)):,} | " + " | ".join(spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in cell]) for cell in cells))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found\ncoins | " + " | ".join(COLUMNS))
    for name in LINES:
        print(f"{name} | " + " | ".join(f"{run(program, *JOBS[name, column][:2], 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}" for column in COLUMNS))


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
