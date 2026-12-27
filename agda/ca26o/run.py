#!/usr/bin/env python3
"""Step CA26O: the client with CA25A's list for the solver, compiled, compared, counted and measured (doc/reports/REPORT-CA26O.md). Run by
hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26o/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26o/run.py record'                the same, but write agda/ca26o/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26o/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca26o/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a search is step CA18B's, the queries are those of steps CA23Q and CA25A, and so are their lists of keys. How often a function
was entered is GHC's own count (`-fhpc`). The times are of a build without it. Everything runs on a copy.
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
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca26o" / "recorded.txt"
MALFORMED: Final = ("wxsq 1 1 1 1 1", "wxsq 1 1 1 1 1 1 1", "ixsq 1 1 1 1 1 1", "wesq 1 1 1 1 1 1", "wxxq 1 1 1 1 1 1", "wxsj 1 1 1 1 1 1", "wfsq 1 1 1 1 1 1", "wyso 1 1 1 1 1 1", "wxs")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26o: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
wide: Final = landed("ca23q")                            # queries with many draws, the evidence, GHC's counters and the clock
parting: Final = landed("ca25a")                         # queries where the lists of keys part, and the three lists
pruning: Final = wide.pruning                            # step CA18B's account of the pruned search
parting.pruning = pruning                                # each of the two has loaded its own copy, and the classes must be the same
ENOUGH: Final[int] = wide.ENOUGH
EVIDENCE: Final = wide.EVIDENCE


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

@dataclass(frozen=True)
class Query:
    """The numbers are t, u, b and c for `w`, `c` and `d`, and t, n, a and 0 for step CA25A's queries."""
    name: str
    t: int
    u: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, way: str, evidence: str, demand: str) -> str:
        return f"{self.name}{way}{evidence}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"

    def guard(self) -> pruning.Guard:
        if self.name in "wcd":
            return wide.guard_of(wide.Query(self.name, self.t, self.u, self.b, self.c, self.budget, self.fuel))
        return parting.guard_of(parting.Query(self.name, self.t, self.u, self.b, self.budget, self.fuel))


# Ways to ask, and the list of the solver for each: all draws (f), the sum's keys (s), or those with the first of all draws in front (m)
WAYS: Final = {"f": "CA19F", "m": "CA25A", "o": "CA23Q", "b": "CA23Q, both indexes", "r": "one key more", "g": "one key more, index for gathering", "i": "one key more, index for the solver",
               "x": "one key more, both indexes", "y": "the same, the key from CA19F's list", "z": "the same, the key from a walk"}
LISTS: Final = {way: "f" if way == "f" else "s" if way in "ob" else "m" for way in WAYS}


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    keys: dict[str, int]                                 # by the solver's list
    verdicts: dict[tuple[str, str], str]                 # by the solver's list, and the evidence
    nodes: dict[str, int]
    skips: dict[str, int]

    def printed(self, way: str, evidence: str, demand: str) -> str:
        listed = "".join(f" ({x},{y})" for x, y in self.found)
        match demand:
            case "q":
                said = self.verdicts[LISTS[way], evidence]
                return f"{listed} {said.split(':')[0] if way == 'f' else said}"
            case "o":
                return self.status + listed
            case "k":
                return str(self.keys[LISTS[way]])
        fail(f"no demand {demand}")


def seen(q: Query) -> Seen:
    guard = q.guard()
    lists = parting.lists(guard)
    whole = pruning.go(guard, q.fuel, None)
    status = pruning.status(whole.cut)
    counted = {"n": None, "a": lists["f"], "s": lists["s"]}
    reports = {some: pruning.go(guard, q.fuel, pruning.Solver(keys, q.budget)) for some, keys in lists.items()}
    said = {(some, evidence): wide.verdict(report, keys, q.fuel) for some, report in reports.items() for evidence, keys in counted.items()}
    if any(report.found != whole.found for report in reports.values()) or any(not v.startswith("unknown") and v != status for v in said.values()):
        fail(f"{q}: the account disagrees with itself")
    return Seen(tuple(whole.found), status, {some: len(keys) for some, keys in lists.items()}, said, {some: r.visits for some, r in reports.items()}, {some: len(r.skips) for some, r in reports.items()})


def grid() -> Iterator[Query]:
    for budget in (0, 1, 2, 3, 4, ENOUGH):
        for name in "lteuh":
            for n in range(5):
                for a in range(3):
                    for t in range(6):
                        for fuel in range(5):
                            yield Query(name, t, n, a, 0, budget, fuel)
        for name in "wc":
            for u in range(3):
                for b in range(3):
                    for c in range(3):
                        for t in range(b + 2 * c + 2):
                            for fuel in range(b + c + u + 2):
                                yield Query(name, t, u, b, c, budget, fuel)
        for b in range(4):
            for t in range(4 * b + 5):
                for fuel in range(b + 2):
                    yield Query("d", t, 0, b, 0, budget, fuel)


ASKED: Final = [("f", "a", "q"), *((way, evidence, demand) for way in "mobrgix" for evidence in "nas" for demand in ("q" if way == "m" else "qo")), *((way, "s", "q") for way in "yz"), *((way, "s", "k") for way in "fobrgixyz")]
PARTS: Final = 32                                        # the requests, dealt out to this many runs of the program


def compared(program: wide.counting.Program) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(q.text(*asked), x.printed(*asked)) for q, x in zip(queries, accounts, strict=True) for asked in ASKED]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, printed, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "against CA19F, how many verdicts are lost (known to CA19F only) and gained (unknown to CA19F only)"
    yield "query | asked | known to CA19F | CA23Q, all draws | CA23Q, the sum's keys | one key more, all draws | one key more, the sum's keys"
    for name in "lteuhwcd":
        some = [x for q, x in zip(queries, accounts, strict=True) if q.name == name]
        cells = []
        for keys, evidence in (("s", "a"), ("s", "s"), ("m", "a"), ("m", "s")):
            said = Counter((known(x, "f", "a"), known(x, keys, evidence)) for x in some)
            if keys == "m" and said[True, False] or (keys, evidence) == ("m", "a") and said[False, True]:
                fail(f"{name}: the theorems don't hold")
            cells.append(f"{said[True, False]} lost, {said[False, True]} gained")
        yield " | ".join(map(str, (name, len(some), sum(known(x, "f", "a") for x in some), *cells)))
    both = Counter((known(x, "s", "s"), known(x, "m", "s")) for x in accounts)
    yield f"with the sum's keys as evidence: {both[True, False]} known to CA23Q only, {both[False, True]} with one key more only"
    yield f"sums without a key: {sum(x.keys['s'] == 0 for x in accounts)} queries, {sum(x.keys['s'] == 0 and x.skips['m'] > 0 for x in accounts)} of them with a skipped subtree"


def known(x: Seen, keys: str, evidence: str) -> bool:
    return not x.verdicts[keys, evidence].startswith("unknown")


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "different keys": Query("w", 40, 20, 40, 20, ENOUGH, 60), "many unused": Query("w", 40, 200, 40, 20, ENOUGH, 60), "refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60),
    "carried": Query("c", 40, 20, 40, 20, ENOUGH, 80), "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40), "no keys in the sum": Query("w", 1, 200, 0, 0, ENOUGH, 60),
    "first key not in the sum": Query("u", 6, 80, 2, 0, ENOUGH, 90), "small": Query("w", 4, 2, 4, 2, ENOUGH, 6)}
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "compared": ("Kics.Runtime", "sameID"), "found": ("CA19G.Index", "find"), "inserted": ("CA19G.Index", "insert")}
Work = dict[str, int]


def counts_of(program: wide.counting.Program, request: str, want: str) -> Work:
    file = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], file)[0]) != want:
        fail(f"{request}: the program prints {got!r}; expected {want!r}")
    text = file.read_text()
    file.unlink()
    return {what: wide.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: wide.counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(case, way, demand) for case in CASES for way in "obrgixyz" for demand in "kq"]
    with ThreadPoolExecutor(4) as pool:
        done = dict(zip(jobs, pool.map(lambda j: counts_of(program, CASES[j[0]].text(j[1], "s", j[2]), accounts[j[0]].printed(j[1], "s", j[2])), jobs), strict=True))
    yield "the sum's keys as evidence. Calls of the search / comparisons of keys, in bits / steps in an index, looking / putting in"
    yield "query | keys: CA23Q, one key more | asked | " + " | ".join(WAYS[way] for way in "obrgixyz")
    for case, x in accounts.items():
        for demand, what in (("k", "the list alone"), ("q", "answers and verdict")):
            row = {way: done[case, way, demand] for way in "obrgixyz"}
            if any(w["nodes"] != (0 if demand == "k" else row["r"]["nodes"]) for way, w in row.items() if way not in "ob"):
                fail(f"{case}: the ways with one key more don't search alike")
            yield " | ".join((case, f"{x.keys['s']}, {x.keys['m']}", what, *(" / ".join(str(w[c]) for c in COUNTED) for w in row.values())))


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way) for case in CASES for way in "obrgixyz"]


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for case, way in TIMED if turn % 2 else reversed(TIMED):
                sample = wide.timing.run(program, CASES[case].text(way, "s", "q"))
                if sample is None or sample.output != accounts[case].printed(way, "s", "q") + "\n":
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
    print("ms: median (range); allocated MB\nquery | " + " | ".join(WAYS[way] for way in "obrgixyz"))
    for case in CASES:
        cells = []
        for rows in (timed[case, way] for way in "obrgixyz"):
            times = [1000 * float(row["elapsed s"]) for row in rows]
            cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")
        print(f"{case} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca26o"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca26o", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca26o" / ".hpc")
                report = "\n".join([*counted(program), *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
