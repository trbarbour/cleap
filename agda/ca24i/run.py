#!/usr/bin/env python3
"""Step CA24I: pages and the status on demand from one session, compiled, compared, counted and measured (doc/reports/REPORT-CA24I.md).
Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24i/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24i/run.py record'                the same, but write agda/ca24i/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24i/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca24i/run.py table <raw.csv>                                            the summary, from the raw samples

The queries and their rows are step CA23G's account, which has no solver and no search in it. What a session does for a schedule is
said here from the rows and the prices alone. How often a function was entered is GHC's own count (`-fhpc`), as in step CA19H, with
a process for each request. The times are of a build without it. Everything runs on a copy.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from itertools import islice, product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca24i" / "recorded.txt"
ALL: Final = 100_000                                     # more than any query has
STATUS: Final = -1                                       # in a schedule, beside the lengths of pages
MALFORMED: Final = ("wn 1 1", "wn", "w", "xn 1 1 1 1", "wx 1 1 1 1", "wn 1 1 1 1 ", "wn 1 1 1 1x", "wn 1 1 1 -1", "wn1 1 1 1")
Schedule = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24i: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
reading: Final = landed("ca23g")                         # the queries, their blocks and rows, and how a count is read
counting: Final = reading.counting                       # GHC's counters, step CA19H
timing: Final = reading.timing                           # how a program is run and measured, step CA11H
WAYS: Final = {"o": "CA19B's solver, kept", "r": "CA23G's reader, twice", "n": "the session", "e": "every row made", "s": "the search"}


@dataclass(frozen=True)
class Query:
    name: str
    n: int
    m: int
    fuel: int

    def text(self, way: str, schedule: Schedule) -> str:
        return f"{self.name}{way} {self.n} {self.m} {self.fuel}" + "".join(f" {q + 1}" for q in schedule)

    def blocks(self) -> list[reading.Block]:
        return reading.blocks(reading.Query(self.name, self.n, self.m, self.fuel, 0))


@dataclass(frozen=True)
class Served:
    printed: str
    priced: int                                          # blocks whose price is compared with the fuel, each once
    settled: int                                         # the same if each status prices all blocks, and a page twice what it reads
    opened: int                                          # blocks of which a first valuation is made
    given: int
    dived: int                                           # blocks that the solver is asked for


def served(q: Query, schedule: Schedule) -> Served:
    """One block after the other, as slowly as the replies allow."""
    blocks, out = q.blocks(), []
    known, block, again = 0, 0, 0                        # how many blocks have a price; the block that is read next; the reader's prices
    cut, opened, given, dived = False, 0, 0, 0
    rows: Iterator[str] = iter(())
    for request in schedule:
        if request == STATUS:
            again += len(blocks)
            while not cut and known < len(blocks):
                cut, known = blocks[known].price > q.fuel, known + 1
            out.append("cut " if cut else "exhausted ")
            continue
        page: list[str] = []
        while len(page) < request:
            if (row := next(rows, None)) is not None:
                page.append(row)
                continue
            if block == len(blocks):
                break
            cut = cut or blocks[block].price > q.fuel
            if blocks[block].price <= q.fuel:
                rows = blocks[block].rows()
                dived += 1
                first = next(rows, None)
                if first is not None:
                    page.append(first)
                    opened += 1
                else:
                    rows = iter(())
            block += 1
            known = max(known, block)
        given += len(page)
        out.append("".join(f"{row} " for row in page))
    return Served("".join(f"{x}| " for x in out), known, again, opened, given, dived)


def schedules() -> list[Schedule]:
    """All schedules of up to three requests of these, and two longer ones."""
    some = (STATUS, 0, 1, 2, ALL)
    return [s for k in range(4) for s in product(some, repeat=k)] + [(1, STATUS, 1, STATUS, 1, STATUS, 3, STATUS, ALL, STATUS), (STATUS, STATUS, 2, 2, 2, 2, 2, STATUS, 1)]


def grid() -> Iterator[Query]:
    for n in range(4):
        for fuel in range(n + 2):
            for name in "wlzrd":
                yield Query(name, n, 0, fuel)
    for name in "pg":
        for m in range(1, 4):
            for n in range(3):
                for fuel in range(m + n + 2):
                    yield Query(name, n, m, fuel)


PARTS: Final = 16                                        # the comparison's requests, dealt out to this many runs of the program


def compared(program: counting.Program) -> Iterator[str]:
    queries, plans = list(grid()), schedules()
    pairs = [(q.text(way, s), served(q, s).printed) for q in queries for s in plans for way in WAYS]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        answers = list(pool.map(lambda k: program.ask([request for request, _ in parts[k]], program.path.parent / f"grid-{k}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, answers, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "grid.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    cuts = sum(any(b.price > q.fuel for b in q.blocks()) for q in queries)
    yield f"compared: {len(queries)} queries, {cuts} of them cut, with {len(plans)} schedules in {len(WAYS)} ways, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "60 productive": Query("g", 10, 60, 70), "60 refuted": Query("p", 10, 60, 70), "60 productive, fuel for 30": Query("g", 10, 60, 40), "one wide block": Query("w", 10, 0, 10)}
SCHEDULES: Final = {
    "the first answer": (1,), "the status": (STATUS,), "the status, then the first answer": (STATUS, 1), "a page of 20, then the status twice": (20, STATUS, STATUS),
    "ten pages of 2, the status after each": (2, STATUS) * 10, "all answers and the status": (ALL, STATUS)}
COUNTED: Final = {"priced": ("CA18D.Word", "need"), "meets": ("CA13H.Store", "meet"), "rows": ("CA15A.Translate", "row"), "grown": ("CA13H.Enumerate", "extend"),
                  "first": ("CA23G.Cursor", "first'45'in"), "next": ("CA23G.Cursor", "next'45'in"), "asked": ("CA24I.Session", "ask'45'status"), "pages": ("CA24I.Session", "page")}
Work = dict[str, int]


def work(program: counting.Program, request: str, want: str) -> Work:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != want:
        fail(f"{request}: the program prints {got[:300]!r}; expected {want[:300]!r}")
    text = counts.read_text()
    return {what: reading.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: counting.Program) -> Iterator[str]:
    jobs = [(case, asked, way) for case in CASES for asked in SCHEDULES for way in "orne"]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, CASES[j[0]].text(j[2], SCHEDULES[j[1]]), served(CASES[j[0]], SCHEDULES[j[1]]).printed), jobs), strict=True))
    yield "blocks priced / steps of the solver / unknowns gone through to make valuations, and for the next ones"
    yield "query | schedule | " + " | ".join(WAYS[way] for way in "orne")
    for case, q in CASES.items():
        for asked, schedule in SCHEDULES.items():
            want, w = served(q, schedule), {way: done[case, asked, way] for way in "orne"}
            yield f"{case} | {asked} | " + " | ".join(f"{x['priced']} / {x['meets']} / {x['grown'] + x['first']}, {x['next']}" for x in w.values())
            new, width = w["n"], q.n
            if (new["priced"], new["first"], new["rows"]) != (want.priced, want.opened * width, want.given * width):
                fail(f"{case}, {asked}: the session does {new}; expected {want}")
            if want.given == 0 and any(new[what] for what in ("rows", "grown", "first", "next")):
                fail(f"{case}, {asked}: a valuation is made for the status: {new}")
            if (w["o"]["rows"], w["o"]["meets"]) != (new["rows"], new["meets"]):
                fail(f"{case}, {asked}: the solver's work differs: {w['o']}, {new}")
            if want.given and w["e"]["grown"] != done[case, "all answers and the status", "o"]["grown"]:
                fail(f"{case}, {asked}: the control doesn't make every row: {w['e']}")


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, asked, way) for case in CASES for asked in SCHEDULES for way in "orn"]


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "schedule", "way", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for case, asked, way in TIMED if turn % 2 else reversed(TIMED):
                last, schedule = turn == samples + 1, SCHEDULES[asked]
                sample = timing.run(program, CASES[case].text(way, schedule), ("-G1", "-A64k", "-F0.01") if last else ())
                if sample is None or sample.output != served(CASES[case], schedule).printed + "\n":
                    fail(f"{case}, {asked}, {way}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, case, asked, way, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")), f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str, str], list[dict[str, str]]] = {}
    live: dict[tuple[str, str, str], float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["schedule"], row["way"])
            if row["round"] == "live":
                live[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)
    print("ms: median (range); allocated MB; live MB\nquery | schedule | " + " | ".join(WAYS[way] for way in "orn"))
    for case in CASES:
        for asked in SCHEDULES:
            cells = []
            for place in ((case, asked, way) for way in "orn"):
                times = [1000 * float(row["elapsed s"]) for row in timed[place]]
                cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {live[place]:.2f}")
            print(f"{case} | {asked} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca24i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca24i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca24i" / ".hpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
