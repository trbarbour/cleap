#!/usr/bin/env python3
"""Step CA23G: one solution of a block after the other, compiled, compared, counted and measured (doc/reports/REPORT-CA23G.md). Run by hand;
the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23g/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23g/run.py record'                the same, but write agda/ca23g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23g/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca23g/run.py table <raw.csv>                                            the summary, from the raw samples

What a query's answers are is said here once more, from the words of the queries: which rows a block has, in binary order. No solver
and no search is in it. How often a function was entered is GHC's own count (`-fhpc`), as in step CA19H, with a process for each
request. The times are of a build without it. Everything runs on a copy.
"""
import csv
import re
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
RECORDED: Final = HERE / "ca23g" / "recorded.txt"
MALFORMED: Final = ("wra 1 1 1", "wra 1 1 1 1 1", "xra 1 1 1 1", "wxa 1 1 1 1", "wrx 1 1 1 1", "wsn 1 1 1 1", "wet 1 1 1 1", "wr")
ALL: Final[int] = 1_000_000


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23g: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
counting: Final = landed("ca19h")                        # GHC's counters
timing: Final = landed("ca11h")                          # how a program is run and measured


# ---------------------------------------------------------------------------------------------------------------------
# The queries, and what must be printed

WAYS: Final = {"s": "search", "o": "CA19B's solver", "r": "reader", "e": "every row made", "b": "reversed"}


@dataclass(frozen=True)
class Query:
    name: str
    n: int                                               # the width of a block
    m: int                                               # how many blocks come before the last one
    fuel: int
    q: int

    def text(self, way: str, demand: str) -> str:
        return f"{self.name}{way}{demand} {self.n} {self.m} {self.fuel} {self.q}"


@dataclass(frozen=True)
class Block:
    price: int
    choices: tuple[str, ...]                             # the bits that each group of positions can have, the first group first

    def rows(self) -> Iterator[str]:
        return map("".join, product(*self.choices)) if all(self.choices) else iter(())


def blocks(q: Query) -> list[Block]:
    wide = Block(q.n, ("01",) * q.n)
    match q.name:
        case "w":
            return [wide]
        case "l":
            return [Block(q.n, ("1",) * q.n)]
        case "z":
            return [Block(q.n, ("",))]
        case "r":
            return [Block((q.n + 1) // 2, tuple(("00", "11") for _ in range(q.n // 2)) + ("01",) * (q.n % 2))]
        case "d":
            return [Block(max(q.n - 1, 0), ("1",) * min(q.n, 1) + ("01",) * max(q.n - 1, 0))]
        case "p" | "g":
            front = ("",) if q.name == "p" else ("1",) * q.n
            return [Block(j + 1 + q.n, front) for j in range(q.m)] + [Block(q.m + q.n, wide.choices)]
    fail(f"no query {q.name}")


def rows(q: Query) -> Iterator[str]:
    """Every answer that is paid, `false` first."""
    return (row for b in blocks(q) if b.price <= q.fuel for row in b.rows())


def printed(q: Query, way: str, demand: str) -> str:
    if demand == "t":
        return "exhausted" if all(b.price <= q.fuel for b in blocks(q)) else "cut"
    if demand == "n":
        found = islice(rows(q), q.q, 2 * q.q)
    elif way == "b":
        found = islice(reversed(list(rows(q))), q.q)
    else:
        found = islice(rows(q), q.q)
    return "".join(f"{row} " for row in found)


def grid() -> Iterator[Query]:
    for n in range(6):
        for fuel in range(n + 2):
            for q in (0, 1, 2, 3, 7, ALL):
                for name in "wlzrd":
                    yield Query(name, n, 0, fuel, q)
    for name in "pg":
        for m in range(4):
            for n in range(4):
                for fuel in range(m + n + 2):
                    for q in (0, 1, 2, 5, ALL):
                        yield Query(name, n, m, fuel, q)


PARTS: Final = 16                                        # the comparison's requests, dealt out to this many runs of the program
ASKED: Final = [("s", "a"), ("s", "t"), ("o", "a"), ("o", "t"), ("o", "n"), ("r", "a"), ("r", "t"), ("r", "n"), ("e", "a"), ("b", "a")]


def compared(program: counting.Program) -> Iterator[str]:
    queries = list(grid())
    pairs = [(q.text(*asked), printed(q, *asked)) for q in queries for asked in ASKED]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        answers = list(pool.map(lambda k: program.ask([request for request, _ in parts[k]], program.path.parent / f"grid-{k}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, answers, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "grid.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    turned = sum(printed(q, "b", "a") != printed(q, "r", "a") for q in queries)
    if not turned:
        fail("the grid doesn't tell a reversed list")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests; the reversed list differs in {turned} queries; {len(MALFORMED)} malformed requests refused"


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "wide": Query("w", 10, 0, 10, 0), "last row only": Query("l", 10, 0, 10, 0), "no solution": Query("z", 10, 0, 10, 0), "not paid": Query("z", 10, 0, 9, 0),
    "repeated keys": Query("r", 10, 0, 5, 0), "decided before": Query("d", 10, 0, 9, 0),
    "behind 8 refuted blocks": Query("p", 10, 8, 18, 0), "behind 8 single rows": Query("g", 10, 8, 18, 0)}
ASKS: Final = (0, 1, 3, ALL)
COUNTED: Final = {"meets": ("CA13H.Store", "meet"), "rows": ("CA15A.Translate", "row"), "grown": ("CA13H.Enumerate", "extend"), "first": ("CA23G.Cursor", "first'45'in"), "next": ("CA23G.Cursor", "next'45'in"),
                  "priced": ("CA18D.Word", "need"), "nodes": ("Kics.Runtime", "search")}


def entered(program: counting.Program, counts: str, module: str, function: str) -> int:
    """`Program.entered` of step CA19H, also for a function without erased arguments, which Agda names `d_`."""
    name = f"MAlonzo.Code.{module}"
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (program.mixes / f"{name}.mix").read_text())
    ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
    if not ticks or int(ticks[1]) != len(boxes):
        fail(f"the counts of {module} can't be read")
    found = {box: int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["du?_{function}_\d+"\]', box)}
    # With both names, the one with the erased arguments only passes on to the other.
    working = [n for box, n in found.items() if '"du_' in box] or list(found.values())
    if len(working) != 1:
        fail(f"{module} has {len(working)} functions {function}")
    return working[0]


def work(program: counting.Program, request: str, want: str) -> dict[str, int]:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != want:
        fail(f"{request}: the program prints {got[:300]!r}; expected {want[:300]!r}")
    text = counts.read_text()
    return {what: entered(program, text, *place) for what, place in COUNTED.items()}


@dataclass(frozen=True)
class Reading:
    priced: int                                          # the blocks that are looked at until there are q answers
    opened: int                                          # those that have a solution
    given: int


def reading(q: Query) -> Reading:
    priced = opened = given = 0
    for b in blocks(q):
        if given >= q.q:
            break
        priced += 1
        found = sum(1 for _ in islice(b.rows(), q.q - given)) if b.price <= q.fuel else 0
        opened, given = opened + (found > 0), given + found
    return Reading(priced, opened, given)


def counted(program: counting.Program) -> Iterator[str]:
    jobs = [(case, way, demand, q) for case in CASES for way in "sore" for demand in "at" for q in (ASKS if demand == "a" else (0,)) if (way, demand) != ("e", "t")]

    def one(job: tuple[str, str, str, int]) -> dict[str, int]:
        case, way, demand, q = job
        query = Query(CASES[case].name, CASES[case].n, CASES[case].m, CASES[case].fuel, q)
        return work(program, query.text(way, demand), printed(query, way, demand))

    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "for the first q answers: blocks priced, steps of the solver / unknowns gone through to make the valuations / of these again for the next one / nodes of the search"
    yield "query | q | " + " | ".join(WAYS[way] for way in "sore")
    for case, query in CASES.items():
        for q in ASKS:
            asked = Query(query.name, query.n, query.m, query.fuel, q)
            want, w = reading(asked), {way: done[case, way, "a", q] for way in "sore"}
            if (w["r"]["priced"], w["r"]["first"], w["r"]["rows"]) != (want.priced, want.opened * query.n, want.given * query.n):
                fail(f"{case}, {q}: the reader does {w['r']}; expected {want}")
            if (w["o"]["rows"], w["o"]["meets"], w["o"]["priced"]) != (w["r"]["rows"], w["r"]["meets"], len(blocks(asked)) if q else 0):
                fail(f"{case}, {q}: the solver does {w['o']}, and the reader {w['r']}")
            if q == 1 and w["o"]["grown"] != want.given * query.n:
                fail(f"{case}: for one answer the solver makes more than one valuation: {w['o']}")
            if q and w["e"]["grown"] != done[case, "o", "a", ALL]["grown"]:
                fail(f"{case}, {q}: the control doesn't make every row: {w['e']}")
            yield f"{case} | {'all' if q == ALL else q} | " + " | ".join(f"{x['priced']}, {x['meets']} / {x['grown'] + x['first']} / {x['next']} / {x['nodes']}" for x in w.values())
        status = {way: done[case, way, "t", 0] for way in "sor"}
        if any(status[way][what] for way in "or" for what in ("meets", "rows", "grown", "first", "next")):
            fail(f"{case}: the status asks the solver: {status}")
    yield "the solver's steps for all blocks: by Agda's own account, and as GHC counts them"
    for case, query in CASES.items():
        if query.fuel >= max(b.price for b in blocks(query)):
            (told,), seen = program.ask([query.text("r", "c")], program.path.parent / "dives.tix"), done[case, "r", "a", ALL]["meets"]
            if int(told) != seen:
                fail(f"{case}: Agda counts {told} steps, and GHC {seen}")
            yield f"{case} | {told} | {seen}"


# ---------------------------------------------------------------------------------------------------------------------
# Times

LARGE: Final = {
    "one of 2^60": Query("w", 60, 0, 60, 1), "1,000 of 2^60": Query("w", 60, 0, 60, 1000), "all of 2^12": Query("w", 12, 0, 12, ALL),
    "one of 2^12": Query("w", 12, 0, 12, 1), "last row of 2^60": Query("l", 60, 0, 60, 1), "none in 2^60": Query("z", 60, 0, 60, 1),
    "one, 60 blocks": Query("g", 10, 60, 70, 1), "all, 60 blocks": Query("g", 4, 60, 64, ALL), "one, behind 60 refuted": Query("p", 10, 60, 70, 1)}
TIMED: Final = [(case, way) for case, q in LARGE.items() for way in "sore" if way in "or" or case in ("all of 2^12", "one of 2^12")]


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for case, way in TIMED if turn % 2 else reversed(TIMED):
                last = turn == samples + 1
                sample = timing.run(program, LARGE[case].text(way, "a"), ("-G1", "-A64k", "-F0.01") if last else ())
                if sample is None or sample.output != printed(LARGE[case], way, "a") + "\n":
                    fail(f"{case}, {way}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, case, way, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")), f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    live: dict[tuple[str, str], float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            if row["round"] == "live":
                live[row["case"], row["way"]] = float(row["live MB"])
            else:
                timed.setdefault((row["case"], row["way"]), []).append(row)
    print("ms: median (range); allocated MB; live MB\nquery | " + " | ".join(WAYS[way] for way in "sore"))
    for case in LARGE:
        cells = []
        for way in "sore":
            if some := timed.get((case, way)):
                times = [1000 * float(row["elapsed s"]) for row in some]
                cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in some):.1f}; {live[case, way]:.2f}")
            else:
                cells.append("-")
        print(f"{case} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca23g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca23g", capture_output=True, text=True)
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
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca23g" / ".hpc")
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
