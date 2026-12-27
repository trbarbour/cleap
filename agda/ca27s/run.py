#!/usr/bin/env python3
"""Step CA27S: generated 2x + 3y = t answered from one prepared line under many grants of fuel, compiled, compared, counted
and measured (doc/reports/REPORT-CA27S.md). Run by hand; the study's check covers agda/clients/CA27S and agda/test/refused/CA27S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27s/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27s/run.py record'                the same, but write agda/ca27s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27s/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27s/run.py memory'                live data, not timed
    python3 agda/ca27s/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds and the price of each; they know no step, no split and no session. For
the larger lines each x is tried alone. What a session sends is put together by a client written here. Calls are counted by GHC
(`-fhpc`) in a program of its own, built with -O0. Times come from GHC's runtime, which tells the program's own time and that
of collections apart from the start of the process.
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
RECORDED: Final = HERE / "ca27s" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27s: {message}")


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


def bought(q: Query, fuel: int) -> list[Pair]:
    return [v for v in solved(q.line) if price(q.line, v) <= fuel]


def text(q: Query, task: str) -> str:
    n = q.line
    return f"{task} {n.a - 1} {n.d - 1} {n.t} {n.b} {n.c} {q.fuel} {q.grant} {q.more}"


def pairs(rows: list[Pair]) -> str:
    return "".join(f"{x},{y} " for x, y in rows)


def tests(line: Line) -> tuple[int, int]:
    """How many tests one preparation makes: for the step, and for the first solution."""
    period = next(k for k in range(1, line.d + 1) if k * line.a % line.d == 0)
    top = min(line.b, line.t // line.a)
    start = next((top - x + 1 for x in range(top, max(-1, top - period), -1) if (line.t - line.a * x) % line.d == 0), min(top + 1, period))
    return min(period, line.d - 1), start


def new_counts(q: Query) -> str:
    known = [bisect_right(priced(q.line), fuel) for fuel in q.fuels()]
    return "".join(f"{b - a} " for a, b in zip(known, known[1:]))


def session_fits(q: Query, printed: str, turned: bool) -> bool:
    """A client that puts each part's rows before and after what it has. Its rows are right after every grant, and its first
    and its last part hold nothing but the two ends of the line."""
    def rows(piece: str) -> list[Pair]:
        return [(int(x), int(y)) for x, y in (p.split(",") for p in piece.split())]

    opening, *sent = printed.split(";")
    if len(sent) != q.more + 1 or sent.pop():
        return False
    parts = [rows(piece) for piece in opening.split("/")]
    everything = list(solved(q.line)[::-1] if turned else solved(q.line))
    for fuel, said in zip(q.fuels(), [None, *sent], strict=True):
        if said is not None:
            six = [rows(piece) for piece in said.split("/")]
            if len(six) != 6:
                return False
            parts = [six[2 * i] + parts[i] + six[2 * i + 1] for i in range(3)]
        wanted = bought(q, fuel)
        if len(parts) != 3 or sum(parts, []) != (wanted[::-1] if turned else wanted):
            return False
        ends = [[everything[0]], [everything[-1]]] if len(everything) > 1 else [everything[:1], everything[:1]]
        if parts[0] not in ([], ends[0]) or parts[2] not in ([], ends[1]) or (len(everything) > 1 and any([v] in ends for v in parts[1])):
            return False
    return True


def right(q: Query, task: str, printed: str) -> bool:
    match task:
        case "u" | "d":
            return session_fits(q, printed, task == "d")
        case "f":
            return printed == pairs(bought(q, q.fuels()[-1]))
        case "g":
            return printed == pairs(bought(q, q.fuels()[-1])[::-1])
        case "n" | "a":
            return printed == new_counts(q)
        case "r" | "s":
            return printed == ";".join(pairs(bought(q, fuel)) for fuel in q.fuels())
        case "t":
            return printed == ";".join(pairs(bought(q, fuel)[::-1]) for fuel in q.fuels())
        case _:
            fail(f"no task {task}")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca27s"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca27s", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca27s" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Line(a, d, t, b, c) for a in range(1, 6) for d in range(1, 6) for b in (0, 1, 2, 5, 8) for c in (0, 1, 3, 8) for t in range(a * b + d * c + 2)]
SMALL: Final = [q for line in GRID for q in (Query(line, 0, 1, line.b + line.c + 1), Query(line, line.b // 2, 3, 3))]
# The generated search itself, for the study's two worths, with more bounds
OFFERS: Final = [q for b in range(9) for c in range(7) for t in range(2 * b + 3 * c + 2) for q in (Query(Line(2, 3, t, b, c), 0, 1, b + c + 1), Query(Line(2, 3, t, b, c), b // 2, 3, 3))]
BIG: Final = [Query(line, max(line.b, line.c), max(1, (line.b + line.c) // 9), 10) for line in (
    Line(2, 3, 1200, 600, 400), Line(3, 2, 1200, 400, 600), Line(1, 1, 500, 500, 500), Line(40, 60, 24000, 500, 500),
    Line(60, 40, 24000, 500, 390), Line(101, 103, 90000, 800, 900))]
MALFORMED: Final = ("u 1 1 1 1 1 1 1", "z 1 1 1 1 1 1 1 1", "u 1 1 1 1 1 1 1 1 1", "s 0 0 1 1 1 1 1 1", "u", "")

Rule = Callable[[Query], bool]


def steps(q: Query) -> list[tuple[list[Pair], list[Pair]]]:
    known = [bought(q, fuel) for fuel in q.fuels()]
    return list(zip(known, known[1:]))


# What a client would have with a simpler rule. True if it is wrong for this request.
FAULTS: Final[dict[str, Rule]] = {
    "the runs of the opening kept for all grants": lambda q: any(old != bought(q, q.fuel) and new != old for old, new in steps(q)),
    "new rows always behind": lambda q: any(new[:len(old)] != old for old, new in steps(q)),
    "new rows always behind, the second coin first": lambda q: any(new[::-1][:len(old)] != old[::-1] for old, new in steps(q)),
    "new rows always at one of the two ends": lambda q: any(new[:len(old)] != old and new[len(new) - len(old):] != old for old, new in steps(q))}


def compared(programs: Programs) -> list[str]:
    work = [(q, task) for q in SMALL for task in "udfgna"] + [(q, task) for q in OFFERS for task in "udst"] + [(q, task) for q in BIG for task in "udfgnar"]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (q, task), line in zip(part, got, strict=True):
                if not right(q, task, line):
                    fail(f"'{text(q, task)}' prints {line[:300]!r}")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    lines = [f"compared: {len(work)} requests with {sum(q.more for q, _ in work)} grants, for {len(GRID)} small lines and {len(BIG)} larger ones by sessions, and for {len(OFFERS) // 2} lines of coins 2 and 3 by the generated searches too"]
    for title, some in (("of the small lines", GRID), ("of the lines of 2 and 3", [q.line for q in OFFERS[::2]])):
        sizes = [len(solved(line)) for line in some]
        ties = sum(len(set(priced(line))) < len(priced(line)) for line in some)
        lines.append(f"  {title} {sizes.count(0)} are empty, {sizes.count(1)} have one solution and {ties} have a tie; {sum(line.a == line.d for line in some)} have equal coins")
    for name, rule in FAULTS.items():
        wrong, two_three = sum(map(rule, SMALL)), sum(map(rule, OFFERS))
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty rule, {name}: wrong for {wrong} of {len(SMALL)} small requests, and for {two_three} of {len(OFFERS)} with coins 2 and 3")
    return lines


ENTERED: Final = {"step": ("CA25L.Enumerate", "d_exact"), "start": ("CA25L.Enumerate", "du_makes"), "splits": ("CA26S.Line", "d_split"), "points": ("CA26S.Line", "d_point")}
GRANTS: Final = (1, 3, 10, 100)


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    def one(work: tuple[Query, str]) -> dict[str, int]:
        q, task = work
        tix = programs.root / f"{text(q, task).replace(' ', '-')}.tix"
        out = programs.printed("counting", [text(q, task)], tix)
        if len(out) != 1 or not right(q, task, out[0]):
            fail(f"'{text(q, task)}' prints something else")
        ticks = tix.read_text()
        return {e: programs.entered(ticks, *where) for e, where in ENTERED.items()}

    lines = [Line(2, 3, 1200, 600, 400), Line(3, 2, 1200, 400, 600), Line(1, 1, 500, 500, 500), Line(101, 103, 90000, 800, 900)]
    work = [(Query(line, priced(line)[0], max(1, (line.b + line.c) // 50), k), task) for line in lines for k in GRANTS for task in "udna"]
    with ThreadPoolExecutor(4) as pool:
        seen = list(zip(work, pool.map(one, work), strict=True))
    said = ["entered: tests for the step / tests for the first solution / splits / points made",
            "coins; target; bounds | grants | rows at the end | session | session, the second coin first | session, numbers only | line prepared again for each grant"]
    for i in range(0, len(seen), 4):
        cells = []
        for (q, task), got in seen[i:i + 4]:
            step, start = tests(q.line)
            often = q.more + 1 if task == "a" else 1
            if (got["step"], got["start"]) != (often * step, often * start):
                fail(f"{text(q, task)}: {got}; expected {often} times {step} and {start} tests")
            # A split makes the two ends of the line to price them, and nothing between.
            ends = 2 * (q.more + 1)
            rows = len(bought(q, q.fuels()[-1])) if task in "ud" else 0
            if got["splits"] != q.more + 1 or got["points"] != rows + ends:
                fail(f"{text(q, task)}: {got}; expected {q.more + 1} splits and {rows} rows")
            cells.append(f"{got['step']} / {got['start']} / {got['splits']} / {got['points']}")
        q = seen[i][0][0]
        n = q.line
        said.append(f"{n.a}, {n.d}; {n.t}; {n.b}, {n.c} | {q.more} | {len(bought(q, q.fuels()[-1]))} | " + " | ".join(cells))
    return said


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

LINES: Final = {"2 and 3": Line(2, 3, 1_200_000, 600_000, 400_000), "1 and 1": Line(1, 1, 200_000, 200_000, 200_000),
                "1,000 and 1,001": Line(1000, 1001, 1_001_999_999, 1_002_000, 1_001_000)}
SHORT: Final = Line(2, 3, 120, 60, 40)


def spaced(line: Line, k: int) -> Query:
    """From the fuel for the cheapest payment to the one for all of them, in k equal grants"""
    low, high = priced(line)[0], priced(line)[-1]
    return Query(line, low, -(-(high - low) // k) or 1, k)


JOBS: Final[dict[tuple[str, str], tuple[Query, str, int]]] = {}
for _name, _line in LINES.items():
    JOBS[_name, "session, 10 grants"] = (spaced(_line, 10), "u", 3)
    JOBS[_name, "the same, second coin first"] = (spaced(_line, 10), "d", 3)
    JOBS[_name, "all rows again, 10 grants"] = (spaced(_line, 10), "r", 1)
    JOBS[_name, "numbers only, 1,000 grants"] = (spaced(_line, 1000), "n", 5)
    JOBS[_name, "the same, line prepared again"] = (spaced(_line, 1000), "a", 1)
COLUMNS: Final = tuple(dict.fromkeys(column for _, column in JOBS))
SEARCHES: Final = {"session": "u", "all rows again": "r", "generated search": "s", "session, second coin first": "d", "generated, second coin first": "t"}
for _column, _task in SEARCHES.items():
    JOBS["short", _column] = (spaced(SHORT, 3), _task, 1 if _task in "st" else 200)


def run(program: Path, q: Query, task: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    with tempfile.TemporaryDirectory() as name:
        said = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{said}", "--machine-readable", *options, "-RTS"], input=(text(q, task) + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        out = done.stdout.splitlines()
        if done.returncode != 0 or len(out) != often or len(set(out)) != 1 or not right(q, task, out[0]):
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

    def cell(name: str, column: str, columns: tuple[str, ...], scale: int) -> str:
        q, task, _ = JOBS[name, column]
        return spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[text(q, task)]])

    for title, columns, scale in (("ms, collections included, median (range)", ("own s", "collections s"), 1000), ("allocated MB", ("allocated MB",), 1)):
        print(f"{title}\ncoins | solutions | " + " | ".join(COLUMNS))
        for name, line in LINES.items():
            print(f"{name} | {len(solved(line)):,} | " + " | ".join(cell(name, column, columns, scale) for column in COLUMNS))
        print(f"2 and 3, target {SHORT.t}, {len(solved(SHORT))} solutions, 3 grants: " + " | ".join(f"{column} {cell('short', column, columns, scale)}" for column in SEARCHES))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found")
    for (name, column), (q, task, _) in JOBS.items():
        print(f"{name} | {column} | {run(program, q, task, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}", flush=True)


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
