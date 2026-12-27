#!/usr/bin/env python3
"""Step CA29O: a check of a page of answers of x + 2 y = t, from an absolute number on and with at most so many rows. The
check compiled, compared, counted and measured (doc/reports/REPORT-CA29O.md). Run by hand; the study's check covers agda/clients/CA29O and agda/test/refused/CA29O only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29o/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29o/run.py record'                the same, but write agda/ca29o/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29o/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29o/run.py memory'                live data, not timed
    python3 agda/ca29o/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected pages come from all pairs within the bounds: the price of each, and the fewest twos first. Calls are counted by GHC (`-fhpc`) in a program of its own, built with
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
from dataclasses import dataclass, replace
from functools import cache
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29o" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29o: {message}")


@dataclass(frozen=True)
class Asked:
    """x + 2 y = t, x up to b, y up to c, under this fuel: at most `most` rows from number `start` on."""
    t: int
    b: int
    c: int
    fuel: int
    start: int
    most: int


@dataclass(frozen=True)
class Page:
    about: Asked
    rows: tuple[Pair, ...]
    next: int
    more: bool
    ended: bool


@dataclass(frozen=True)
class Query:
    asked: Asked
    page: str
    k: int = 0


@cache
def answers(t: int, b: int, c: int, fuel: int) -> tuple[Pair, ...]:
    """One unit for each number looked at above the one that is taken, and one more if that isn't 0."""
    pairs = (((t - 2 * y, y) for y in range(min(c, t // 2) + 1) if t - 2 * y <= b) if b > 100 else
             ((x, y) for y in range(c + 1) for x in range(b + 1) if x + 2 * y == t))
    return tuple((x, y) for x, y in pairs if b - x + (x > 0) + c - y + (y > 0) <= fuel)


def right(q: Asked) -> Page:
    known = answers(q.t, q.b, q.c, q.fuel)
    rows = known[q.start:q.start + q.most]
    return Page(q, rows, q.start + len(rows), q.start + len(rows) < len(known), q.b + q.c <= q.fuel)


@cache
def given(g: Query) -> Page:
    q, k = g.asked, g.k
    p = right(q)
    match g.page:
        case "g" | "s": return p
        case "d": return replace(p, rows=tuple(p.rows[i - 1] if i == k + 1 else v for i, v in enumerate(p.rows)))
        case "m":
            longer = right(replace(q, most=q.most + 1))
            return replace(longer, about=q, rows=longer.rows[:k] + longer.rows[k + 1:])
        case "o": return replace(right(replace(q, most=q.most + k)), about=q)
        case "h": return replace(right(replace(q, most=max(q.most - 1, 0))), about=q)
        case "n": return replace(p, next=p.next + 1)
        case "e": return replace(p, more=not p.more)
        case "z": return replace(p, ended=not p.ended)
        case "f": return right(replace(q, fuel=q.fuel + 1))
        case "q": return right(replace(q, t=q.t + 1))
        case _: fail(f"no page {g.page}")


def verdict(q: Asked, p: Page) -> str:
    """By the slice, and not by any test of a row."""
    known, n = answers(q.t, q.b, q.c, q.fuel), len(p.rows)
    if p.about != q: return "question"
    if n > q.most: return "long"
    if p.rows != known[q.start:q.start + n]: return "row"
    if p.next != q.start + n: return "next"
    if p.ended != (q.b + q.c <= q.fuel): return "status"
    if n < q.most and q.start + n < len(known): return "short"
    return "ok" if p.more == (q.start + n < len(known)) else "more"


def row_checks(q: Asked, p: Page) -> int:
    """The rows up to the first wrong one, and the next one if it comes to that."""
    if verdict(q, p) in ("question", "long"):
        return 0
    known = answers(q.t, q.b, q.c, q.fuel)[q.start:]
    wrong = next((i for i, v in enumerate(p.rows) if i >= len(known) or known[i] != v), None)
    return wrong + 1 if wrong is not None else len(p.rows) + (verdict(q, p) not in ("next", "status"))


def text(g: Query, task: str) -> str:
    q = g.asked
    return f"{task}{g.page} {q.t} {q.b} {q.c} {q.fuel} {q.start} {q.most} {g.k}"


@cache
def said(g: Query, task: str) -> str:
    p = given(g)
    match task:
        case "v": return verdict(g.asked, p)
        case "l": return "ok" if p == right(g.asked) else "no"
        case "p": return "".join(f"{x},{y} " for x, y in p.rows) + f"{p.next} {'more' if p.more else 'none'} {'exhausted' if p.ended else 'cut'}"
        case "r": return str(len(p.rows))
        case _: fail(f"no task {task}")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca29o"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca29o", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca29o" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}(_\d+)?"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Asked(t, b, c, fuel, start, most) for t in range(8) for b in range(0, 8, 2) for c in range(4) for fuel in range(b + c + 2)
               for start in range(len(answers(t, b, c, fuel)) + 2) for most in range(4)]
PAGES: Final = "gsdmohnezfq"
MALFORMED: Final = ("vg 1 1 1 1 1 1", "xg 1 1 1 1 1 1 1", "vg 1 1 1 1 1 1 1 1", "v", "")


def compared(programs: Programs) -> list[str]:
    cases = [Query(q, page, k) for q in GRID for page in PAGES for k in (range(q.most + 1) if page == "m" else range(max(q.most - 1, 1)) if page == "d" else (1,))]
    work = [(g, task) for g in cases for task in "vl"] + [(Query(q, page), "p") for q in GRID for page in "gs"]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (g, task), line in zip(part, got, strict=True):
                if line != said(g, task):
                    fail(f"'{text(g, task)}' prints {line!r} and not {said(g, task)!r}")
                if task == "v" and (line == "ok") != (given(g) == right(g.asked)):
                    fail(f"the model's verdict on {text(g, task)} isn't exact")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    names = [said(g, "v") for g in cases]
    pages = [right(q) for q in GRID]
    kinds = {(m, e): sum(p.more == m and p.ended == e for p in pages) for m in (True, False) for e in (False, True)}
    # Simpler checks
    unmarked = sum(verdict(g.asked, replace(given(g), about=g.asked)) == "ok" for g in cases if said(g, "v") == "question")
    by_status = sum(p.more != (not p.ended) for p in pages)
    by_length = sum(p.more != (len(p.rows) == p.about.most) for p in pages)
    if not unmarked * by_status * by_length:
        fail("the grid doesn't notice a simpler check")
    return [f"compared: {len(work)} requests: the verdicts on {len(cases)} pages, each compared with the slice as well, and {2 * len(GRID)} right pages printed, by arithmetic and from the generated search",
            f"  {len(GRID)} questions: targets 0 to 7, bounds 0 to 6 and 0 to 3, every fuel up to one more than both, every start up to two past the last row, 0 to 3 rows",
            "  verdicts: " + ", ".join(f"{names.count(n)} {n}" for n in ("ok", "question", "long", "row", "next", "status", "short", "more")),
            f"  right pages: {kinds[True, False]} with more rows and cut, {kinds[True, True]} with more rows and ended, {kinds[False, False]} with none and cut, {kinds[False, True]} with none and ended",
            f"  without the label, {unmarked} pages for another question would pass",
            f"  taking `cut` for more rows is wrong for {by_status} questions, and taking a full page for more rows for {by_length}"]


LINE: Final = Asked(2_000_000, 2_000_000, 1_000_000, 1_500_000, 400_000, 100)     # 499,999 answers
ENTERED: Final = {"rows checked": ("CA28K.Check", "d_check")}


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    small = Asked(2000, 2000, 1000, 1500, 400, 50)
    work = [Query(small, "g"), Query(replace(small, start=0), "g"), Query(replace(small, most=0), "g"), Query(small, "o", 300), Query(small, "d", 48), Query(small, "m", 0), Query(small, "h"), Query(small, "n")]
    lines = ["entered: rows checked", "request | verdict | entered"]
    for g in work:
        tix = programs.root / f"{text(g, 'v').replace(' ', '-')}.tix"
        if programs.printed("counting", [text(g, "v")], tix) != [said(g, "v")]:
            fail(f"'{text(g, 'v')}' prints something else")
        got = programs.entered(tix.read_text(), *ENTERED["rows checked"])
        if got != row_checks(g.asked, given(g)):
            fail(f"{text(g, 'v')}: {got}, and not {row_checks(g.asked, given(g))}")
        lines.append(f"{text(g, 'v')} | {said(g, 'v')} | {got}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

SHORT: Final = Asked(60, 60, 30, 100, 10, 10)
JOBS: Final[dict[str, tuple[Query, str, int]]] = {
    "100 rows from number 400,000: checked": (Query(LINE, "g"), "v", 500),
    "the same, made again and compared": (Query(LINE, "g"), "l", 500),
    "the same, only made": (Query(LINE, "g"), "r", 500),
    "10,000 rows from there: checked": (Query(replace(LINE, most=10_000), "g"), "v", 20),
    "the 10,000, made again and compared": (Query(replace(LINE, most=10_000), "g"), "l", 20),
    "the 10,000, only made": (Query(replace(LINE, most=10_000), "g"), "r", 20),
    "no rows, whether there are more: checked": (Query(replace(LINE, most=0), "g"), "v", 5000),
    "10 of 31 rows by arithmetic: checked": (Query(SHORT, "g"), "v", 2000),
    "the same page from the generated search: checked": (Query(SHORT, "s"), "v", 1)}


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
