#!/usr/bin/env python3
"""Step CA27C: the ways to spend two solver budgets, compiled, compared, counted and measured (doc/reports/REPORT-CA27C.md). Run by hand;
the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27c/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27c/run.py record'                the same, but write agda/ca27c/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27c/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca27c/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a search is step CA18B's, and the queries are those of steps CA18B, CA23Q and CA25A. How often a function was entered is
GHC's own count (`-fhpc`). The times are of a build without it. Everything runs on a copy.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca27c" / "recorded.txt"
MALFORMED: Final = ("wk 1 1 1 1 1 1", "wk 1 1 1 1 1 1 1 1", "xk 1 1 1 1 1 1 1", "wx 1 1 1 1 1 1 1", "wk 1 1 1 1 1 x 1", "w 1 1 1 1 1 1 1", "wk")
Told = Literal["c", "e", "u"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27c: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
wide: Final = landed("ca23q")                            # queries with many draws, GHC's counters and the clock
parting: Final = landed("ca25a")                         # `late`, and the lists of keys
pruning: Final = wide.pruning                            # step CA18B's account of the pruned search
parting.pruning = pruning                                # each of the two has loaded its own copy, and the classes must be the same


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

WAYS: Final = {"k": "the smaller", "l": "the larger", "e": "smaller, then larger", "f": "larger, then smaller", "s": "one search with both", "b": "always both", "t": "the larger, settled"}


@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int

    def text(self, way: str, smaller: int, larger: int, fuel: int) -> str:
        return f"{self.name}{way} {self.t} {self.u} {self.b} {self.c} {smaller} {larger} {fuel}"

    def guard(self) -> pruning.Guard:
        match self.name:
            case "c":
                return pruning.payment(self.t, self.b, self.c)
            case "w" | "d":
                return wide.guard_of(wide.Query(self.name, self.t, self.u, self.b, self.c, 0, 0))
            case "l":
                return parting.guard_of(parting.Query("l", self.t, self.u, self.b, 0, 0))
        fail(f"no query {self}")


@dataclass(frozen=True)
class Search:
    told: Told
    visits: int
    looked: int


@cache
def whole(q: Query, fuel: int) -> tuple[str, str]:
    """The ordinary search, without hints and solver: its status, and its list as it is printed."""
    report = pruning.go(q.guard(), fuel, None)
    return "c" if report.cut else "e", "".join(f" ({x},{y})" for x, y in report.found)


@cache
def search(q: Query, budget: int, fuel: int) -> Search:
    guard = q.guard()
    solver = pruning.Solver(parting.lists(guard)["f"], budget)
    report = pruning.go(guard, fuel, solver)
    known = pruning.told(solver, report)
    status, found = whole(q, fuel)
    told: Told = "u" if known is None else "c" if known else "e"
    if "".join(f" ({x},{y})" for x, y in report.found) != found or told not in ("u", status):
        fail(f"{q}, {budget}, {fuel}: the account disagrees with itself")
    return Search(told, report.visits, report.looked)


def spent(q: Query, way: str, smaller: int, larger: int, fuel: int) -> tuple[Search, ...]:
    """The searches with a solver that this way does."""
    first, second = (search(q, budget, fuel) for budget in (smaller, larger))
    match way:
        case "k":
            return (first,)
        case "l" | "t":
            return (second,)
        case "e":
            return (first,) if first.told != "u" else (first, second)
        case "f":
            return (second,) if second.told != "u" else (second, first)
        case "s":
            return (search(q, smaller + larger, fuel),)
        case "b":
            return first, second
    fail(f"no way {way}")


def printed(q: Query, way: str, smaller: int, larger: int, fuel: int) -> str:
    status, found = whole(q, fuel)
    if way == "t":
        return status + found
    done = spent(q, way, smaller, larger, fuel)
    told = next((s.told for s in done if s.told != "u"), "u")
    return ("".join(s.told for s in done) + " " if way == "b" else "") + told + found


def queries() -> Iterator[Query]:
    for b, c in product(range(4), range(3)):
        for t in range(b + 2 * c + 2):
            yield Query("c", t, 0, b, c)
            if b < 3:
                yield from (Query("w", t, u, b, c) for u in range(1, 3))
    for b in range(4):
        yield from (Query("d", t, 0, b, 0) for t in range(4 * b + 2))
    yield from (Query("l", t, n, a, 0) for n in range(4) for a in range(3) for t in range(5))


BUDGETS: Final = (0, 1, 2, 3, 20)
PAIRS: Final = tuple((k, l) for k in BUDGETS for l in BUDGETS if k <= l)
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def compared(program: wide.counting.Program) -> Iterator[str]:
    grid = [(q, k, l, fuel) for q in queries() for k, l in PAIRS for fuel in range(6)]
    pairs = [(q.text(way, k, l, fuel), printed(q, way, k, l, fuel)) for q, k, l, fuel in grid for way in WAYS]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for part, lines in zip(parts, got, strict=True):
        for (request, want), line in zip(part, lines, strict=True):
            if line != want:
                fail(f"{request}: the program prints {line!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(pairs)} requests, {len(WAYS)} ways for each of {len(grid)} choices of query, budgets and fuel; {len(MALFORMED)} malformed requests refused"
    seen: Counter[str] = Counter()
    for q, k, l, fuel in grid:
        if k == l:
            continue
        a, b, one = (search(q, budget, fuel) for budget in (k, l, k + l))
        both = "both tell" if b.told != "u" else "only the smaller tells" if a.told != "u" else "neither tells"
        if (a.told == "u" and b.told != "u") or (b.told == "u" and one.told != "u") or not one.visits <= b.visits <= a.visits:
            fail(f"{q}, {k}, {l}, {fuel}: a larger budget knows more, or visits more")
        seen[both] += 1
        seen["one search with both budgets is silent although the larger tells"] += b.told != "u" and one.told == "u"
        seen["the larger looks at more constraints"] += b.looked > a.looked
        seen["the larger looks at fewer constraints"] += b.looked < a.looked
        first = sum(s.visits for s in spent(q, "f", k, l, fuel))
        seen["larger first visits fewer nodes than the smaller alone"] += first < a.visits
        seen["larger first visits more nodes than the smaller alone"] += first > a.visits
    yield f"two different budgets: {sum(k != l for _, k, l, _ in grid)}; a larger one that knows or visits more: 0"
    yield from (f"  {what}: {seen[what]}" for what in ("both tell", "only the smaller tells", "neither tells", *sorted(w for w in seen if " tell" not in w or " search " in w)))


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "both tell, cut": (Query("w", 60, 4, 40, 20), 1, 8, 30), "both tell, exhausted": (Query("w", 60, 4, 40, 20), 1, 8, 64),
    "only the smaller tells": (Query("w", 4, 2, 40, 20), 1, 4, 60), "neither tells": (Query("w", 80, 20, 40, 20), 1, 8, 40),
    "one draw, repeated keys": (Query("d", 83, 0, 40, 0), 1, 32, 40), "a budget of zero": (Query("w", 60, 4, 40, 20), 0, 8, 64)}
COUNTED: Final = {"searches": ("CA22O.Use", "made'45'with"), "nodes": ("CA22O.Search", "walk"), "constraints": ("CA13H.Store", "tell"), "ordinary": ("Kics.Runtime", "search")}
Work = dict[str, int]


def counts_of(program: wide.counting.Program, request: str, want: str) -> Work:
    file = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], file)[0]) != want:
        fail(f"{request}: the program prints {got!r}; expected {want!r}")
    text = file.read_text()
    file.unlink()
    return {what: wide.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: wide.counting.Program) -> Iterator[str]:
    jobs = [(case, way) for case in CASES for way in WAYS]

    def one(job: tuple[str, str]) -> Work:
        (q, *numbers), way = CASES[job[0]], job[1]
        return counts_of(program, q.text(way, *numbers), printed(q, way, *numbers))
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "searches with a solver / calls of the search / constraints looked at / calls of the ordinary search"
    yield "query | budgets | told by each | " + " | ".join(WAYS.values())
    for case, (q, k, l, fuel) in CASES.items():
        for way in WAYS:
            account, work = spent(q, way, k, l, fuel), done[case, way]
            if (work["searches"], work["constraints"]) != (len(account), sum(s.looked for s in account)):
                fail(f"{case}, {way}: counted {work}, but the account has {account}")
        yield " | ".join((case, f"{k}, {l}", search(q, k, fuel).told + search(q, l, fuel).told, *(" / ".join(str(done[case, way][c]) for c in COUNTED) for way in WAYS)))


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way) for case in CASES for way in WAYS]


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {(case, way): printed(q, way, k, l, fuel) + "\n" for case, (q, k, l, fuel) in CASES.items() for way in WAYS}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for case, way in TIMED if turn % 2 else reversed(TIMED):
                q, *numbers = CASES[case]
                sample = wide.timing.run(program, q.text(way, *numbers))
                if sample is None or sample.output != wanted[case, way]:
                    fail(f"{case}, {way}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, case, way, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)
    print("ms: median (range); allocated MB\nquery | " + " | ".join(WAYS.values()))
    for case in CASES:
        cells = []
        for rows in (timed[case, way] for way in WAYS):
            times = [1000 * float(row["elapsed s"]) for row in rows]
            cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")
        print(f"{case} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca27c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca27c", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca27c" / ".hpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
