#!/usr/bin/env python3
"""Step CA30O: two adjacent pages of the answers of x + 2 y = t, put together. Checking each page is compared with checking
the longer page once: results, rows checked and time (doc/reports/REPORT-CA30O.md). Run by hand; the study's check covers
agda/clients/CA30O and agda/test/refused/CA30O only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30o/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30o/run.py record'                the same, but write agda/ca30o/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30o/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30o/run.py memory'                live data, not timed
    python3 agda/ca30o/run.py table <raw.csv>                                            the table, from the raw samples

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
RECORDED: Final = HERE / "ca30o" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30o: {message}")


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
    """A first page of `asked.most` rows and a second one of `n`"""
    asked: Asked
    pages: str
    n: int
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


def changed(page: str, q: Asked, k: int) -> Page:
    p = right(q)
    match page:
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
        case _: fail(f"no page {page}")


@cache
def given(g: Query) -> tuple[Page, Page]:
    q, first, second = g.asked, g.pages[0], g.pages[1]
    one = right(replace(q, most=q.most + 1)) if first == "w" else changed(first, q, g.k)
    then = replace(q, start=one.next, most=g.n)
    match second:
        case "u": return one, right(replace(then, start=then.start + 1))
        case "b": return one, right(replace(then, start=max(then.start - 1, 0)))
        case "w": return one, right(replace(then, most=max(g.n - 1, 0)))
        case _: return one, changed(second, then, g.k)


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


def joined(one: Page, two: Page) -> Page | str:
    a, b = one.about, two.about
    if (a.t, a.b, a.c, a.fuel) != (b.t, b.b, b.c, b.fuel): return "query"
    if b.start != one.next: return "gap"
    return replace(two, about=replace(a, most=a.most + b.most), rows=one.rows + two.rows)


def shown(p: Page) -> str:
    rows = "".join(f"{x},{y} " for x, y in p.rows)
    return f"{p.about.start}+{p.about.most}: {rows}{p.next} {'more' if p.more else 'none'} {'exhausted' if p.ended else 'cut'}"


def text(g: Query, task: str) -> str:
    q = g.asked
    return f"{task}{g.pages} {q.t} {q.b} {q.c} {q.fuel} {q.start} {q.most} {g.n} {g.k}"


@cache
def said(g: Query, task: str) -> str:
    one, two = given(g)
    longer = joined(one, two)
    match task:
        case "p": return longer if isinstance(longer, str) else shown(longer)
        case "i":
            for name, q, p in (("first", g.asked, one), ("second", replace(g.asked, start=one.next, most=g.n), two)):
                if verdict(q, p) != "ok": return f"{name} {verdict(q, p)}"
        case "a":
            if isinstance(longer, str): return longer
            whole = verdict(replace(g.asked, most=g.asked.most + g.n), longer)
            if whole != "ok": return f"whole {whole}"
        case _: fail(f"no task {task}")
    return longer if isinstance(longer, str) else f"ok {len(longer.rows)}"


def rows_checked(g: Query, task: str) -> int:
    one, two = given(g)
    longer = joined(one, two)
    if task == "a":
        return 0 if isinstance(longer, str) else row_checks(replace(g.asked, most=g.asked.most + g.n), longer)
    first = row_checks(g.asked, one)
    return first + (row_checks(replace(g.asked, start=one.next, most=g.n), two) if verdict(g.asked, one) == "ok" else 0)


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca30o"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca30o", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca30o" / ".hpc" / f"{name}.mix").read_text())
        found = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', ticks)
        if not found or int(found[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, found[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}(_\d+)?"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


GRID: Final = [Query(Asked(t, b, c, fuel, start, most), "gg", n) for t in range(7) for b in (0, 2, 4, 6) for c in range(4) for fuel in range(max(b + c - 3, 0), b + c + 2)
               for start in range(len(answers(t, b, c, fuel)) + 2) for most in range(4) for n in range(3)]
CHANGED: Final = "dmohnezfq"
PAIRS: Final = ["gg", "ss", "gu", "gb", "ww", *(c + "g" for c in CHANGED), *("g" + c for c in CHANGED), "ez", "ff", "qq"]
MALFORMED: Final = ("igg 1 1 1 1 1 1 1", "xgg 1 1 1 1 1 1 1 1", "igg 1 1 1 1 1 1 1 1 1", "ig", "")


def compared(programs: Programs) -> list[str]:
    cases = [replace(g, pages=pages, k=1 if "o" in pages else 0) for g in GRID for pages in PAIRS]
    work = [(g, task) for g in cases for task in "iap"]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (g, task), line in zip(part, got, strict=True):
                if line != said(g, task):
                    fail(f"'{text(g, task)}' prints {line!r} and not {said(g, task)!r}")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    good = [g for g in cases if g.pages in ("gg", "ss")]
    for g in good:
        if said(g, "p") != shown(right(replace(g.asked, most=g.asked.most + g.n))):
            fail(f"{text(g, 'p')} isn't the slice")
    each, once = ([said(g, task) for g in cases] for task in "ia")
    if any(a.startswith("ok") and b != a for a, b in zip(each, once, strict=True)):
        fail("a pair passes one by one and not at once")
    only = [g for g, a, b in zip(cases, each, once, strict=True) if b.startswith("ok") and not a.startswith("ok")]
    for g in only:
        if joined(*given(g)) != right(replace(g.asked, most=g.asked.most + g.n)):
            fail(f"{text(g, 'a')} passes and isn't the slice")
    if not only:
        fail("the pairs don't tell the two ways apart")
    firsts = [given(g)[0] for g in GRID]
    kinds = {(m, e): sum(p.more == m and p.ended == e for p in firsts) for m in (True, False) for e in (False, True)}
    # Two ways to put pages together that are too simple: the start from the length that was asked for, and pages without their label
    by_length = sum(given(g)[0].next != g.asked.start + g.asked.most for g in GRID)
    unlabelled = sum(said(g, "p") == "query" and replace(given(g)[1], about=right(replace(g.asked, start=given(g)[0].next, most=g.n)).about) ==
                     right(replace(g.asked, start=given(g)[0].next, most=g.n)) for g in cases if g.pages in ("gf", "gq"))
    if not by_length * unlabelled:
        fail("the grid doesn't notice a simpler way")
    counts: dict[str, int] = {}
    for line in each:
        counts[line.split()[0]] = counts.get(line.split()[0], 0) + 1
    others: dict[str, int] = {}
    for line in once:
        others[line.split()[0]] = others.get(line.split()[0], 0) + 1
    return [f"compared: {len(work)} requests, for {len(cases)} pairs of pages: checked one by one, checked at once, and put together",
            f"  {len(GRID)} questions: targets 0 to 6, x up to 0, 2, 4 or 6, y up to 0 to 3, five fuels up to one more than both, every start up to two past the last row, 0 to 3 rows and then 0 to 2",
            "  one by one: " + ", ".join(f"{n} {name}" for name, n in sorted(counts.items())),
            "  at once: " + ", ".join(f"{n} {name}" for name, n in sorted(others.items())),
            f"  {len(good)} right pairs, by arithmetic and from the generated search: always the longer slice",
            f"  passed at once only: {len(only)} (" + ", ".join(f"{sum(g.pages == p for g in only)} {p}" for p in PAIRS if any(g.pages == p for g in only)) + "); the longer page is right in all of them",
            f"  right first pages: {kinds[True, False]} with more rows and cut, {kinds[True, True]} with more rows and ended, {kinds[False, False]} with none and cut, {kinds[False, True]} with none and ended",
            f"  starting the second page at the length that was asked for, and not at the returned number, is wrong for {by_length} questions",
            f"  without labels, {unlabelled} second pages for another fuel or equation can't be told from the right one"]


LINE: Final = Asked(2_000_000, 2_000_000, 1_000_000, 1_500_000, 400_000, 100)     # 499,999 answers
ENTERED: Final = {"rows checked": ("CA28K.Check", "d_check")}


def counted(programs: Programs) -> list[str]:
    """How often the parts are entered. Each request is a process of its own."""
    small = Asked(2000, 2000, 1000, 1500, 300, 50)
    pairs = [Query(small, "gg", 50), Query(small, "gg", 0), Query(replace(small, most=0), "gg", 0), Query(small, "dg", 50, 0), Query(small, "gd", 50, 0), Query(small, "gf", 50),
             Query(small, "go", 50, 300), Query(small, "gu", 50), Query(small, "zg", 50)]
    work = [(g, task) for g in pairs for task in "ia"]
    lines = ["entered: rows checked", "request | verdict | entered"]
    for g, task in work:
        tix = programs.root / f"{text(g, task).replace(' ', '-')}.tix"
        if programs.printed("counting", [text(g, task)], tix) != [said(g, task)]:
            fail(f"'{text(g, task)}' prints something else")
        got = programs.entered(tix.read_text(), *ENTERED["rows checked"])
        if got != rows_checked(g, task):
            fail(f"{text(g, task)}: {got}, and not {rows_checked(g, task)}")
        lines.append(f"{text(g, task)} | {said(g, task)} | {got}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

LOADS: Final[dict[str, tuple[Query, int]]] = {
    "100 rows, then 100": (Query(LINE, "gg", 100), 200),
    "5,000 rows, then 5,000": (Query(replace(LINE, most=5000), "gg", 5000), 20),
    "1 row, then 1": (Query(replace(LINE, most=1), "gg", 1), 2000),
    "no rows, twice": (Query(replace(LINE, most=0), "gg", 0), 2000),
    "100 rows, then 100, wrong at row 2": (Query(LINE, "dg", 100, 0), 200),
    "100 rows, then 100 for more fuel": (Query(LINE, "gf", 100), 200)}
WAYS: Final = {"i": "one by one", "a": "at once"}
JOBS: Final[dict[str, tuple[Query, str, int]]] = {f"{name}: {way}": (g, task, often) for name, (g, often) in LOADS.items() for task, way in WAYS.items()}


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
