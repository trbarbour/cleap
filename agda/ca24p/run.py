#!/usr/bin/env python3
"""Step CA24P: CA19F's interface as it landed, and the private copy with CA23Q's route behind it, compared, counted and measured
(doc/reports/REPORT-CA24P.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24p/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24p/run.py record'                the same, but write agda/ca24p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24p/run.py live <raw.csv>'        live megabytes, added to the same file
    python3 agda/ca24p/run.py table <raw.csv>                                            the summary, from the raw samples
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24p/run.py migrate'               the two diffs, each tried on a copy

The queries are step CA23Q's, and the account of a search is step CA18B's. What CA19F tells is computed here from a search with the
keys of all draws. How often a function was entered is GHC's own count (`-fhpc`), as in step CA19H, with a process for each request.
The times are of a build without it. Everything runs on a copy.
"""
import csv
import re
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
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca24p" / "recorded.txt"
MALFORMED: Final = ("wsq 1 1 1 1 1", "wsq 1 1 1 1 1 1 1", "xsq 1 1 1 1 1 1", "wxq 1 1 1 1 1 1", "wsx 1 1 1 1 1 1", "wfe 1 1 1 1 1 1", "wfv 1 1 1 1 1 1", "wkr 1 1 1 1 1 1", "ws")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24p: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


class Sample(Protocol):
    """What `timing.run` tells of a process."""
    output: str
    elapsed: float
    cpu: float
    allocated: float
    live: float


sys.dont_write_bytecode = True
queries: Final = landed("ca23q")                         # the queries, and what CA20F says of them
counting: Final = queries.counting                       # GHC's counters
timing: Final = queries.timing                           # how a program is run and measured
pruning: Final = counting.pruning                        # step CA18B's account of the pruned search
Query = queries.Query
ENOUGH: Final[int] = counting.ENOUGH

CLIENTS: Final = {"f": "CA19F", "k": "the copy, same keys", "n": "the sum's keys, no evidence", "a": "the sum's keys, evidence of all draws", "s": "the sum's keys, their evidence"}
DEMANDS: Final = {"a": "answers", "j": "told", "q": "both", "o": "settled", "g": "both, then settled", "v": "verdict alone"}
ORDINARY: Final = ("f", "r")                             # the search without a package


def text(q: Query, client: str, demand: str) -> str:
    return f"{q.name}{client}{demand} {q.t} {q.u} {q.b} {q.c} {q.budget} {q.fuel}"


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

@dataclass(frozen=True)
class Seen:
    """What a client knows of a query."""
    found: tuple[tuple[int, int], ...]
    status: str
    verdict: str
    keys: int                                            # how many are counted for the status
    skips: int

    @property
    def unknown(self) -> bool:
        return self.verdict.startswith("unknown")

    def printed(self, demand: str) -> str:
        listed, told = "".join(f" ({x},{y})" for x, y in self.found), self.verdict.split(":")[0]
        return {"a": listed, "j": told, "q": f"{listed} {told}", "o": self.status + listed, "r": self.status + listed, "e": f"{listed} {self.verdict}", "v": self.verdict,
                "g": f"{listed} {told}" + (f", settled as {self.status}" if self.unknown else "")}[demand]


def seen(q: Query) -> dict[str, Seen]:
    short = queries.seen(q)
    of = {e: Seen(short.found, short.status, short.verdicts[e], short.keys[e], short.skips) for e in "nas"}
    if q.name == "f":
        return {"f": of["a"], "k": of["a"], **of}
    guard = queries.guard_of(q)
    keys = queries.once(iter(queries.draws_met(guard)))
    long = pruning.go(guard, q.fuel, pruning.Solver(keys, q.budget))
    if tuple(long.found) != short.found:
        fail(f"{q}: the answers depend on the solver's keys")
    same = Seen(short.found, short.status, queries.verdict(long, keys, q.fuel), len(keys), len(long.skips))
    return {"f": same, "k": same, **of}


PARTS: Final = 32                                        # the comparison's requests, dealt out to this many runs of the program


def compared(program: counting.Program) -> Iterator[str]:
    asked = list(queries.grid())
    accounts = [seen(q) for q in asked]
    pairs = [(text(q, client, demand), x[client].printed(demand)) for q, x in zip(asked, accounts, strict=True) for client in CLIENTS for demand in ("ajqogr" if client == "f" else "ajqogev")]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, printed, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "query | asked | known by " + " | ".join(CLIENTS.values()) + " | the last two know, CA19F doesn't | CA19F knows, the last two don't"
    for name in "wcdf":
        some = [x for q, x in zip(asked, accounts, strict=True) if q.name == name]
        known = Counter(client for x in some for client in CLIENTS if not x[client].unknown)
        more = [sum(x["f"].unknown and not x[client].unknown for x in some) for client in "as"]
        less = [sum(x[client].unknown and not x["f"].unknown for x in some) for client in "as"]
        yield " | ".join(map(str, (name, len(some), *(known[client] for client in CLIENTS), f"{more[0]}, {more[1]}", f"{less[0]}, {less[1]}")))


# ---------------------------------------------------------------------------------------------------------------------
# Counts

LARGEST: Final = "twice the size"
CASES: Final = {
    "nothing skipped, 200 unused keys": Query("w", 0, 200, 0, 0, ENOUGH, 60),
    "no budget, so nothing skipped": Query("w", 40, 20, 40, 20, 0, 60),
    "refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60),
    "fuel for the sum's keys": Query("w", 40, 20, 40, 20, ENOUGH, 60),
    "the same, 200 unused keys": Query("w", 40, 200, 40, 20, ENOUGH, 60),
    LARGEST: Query("w", 80, 20, 80, 40, ENOUGH, 120),
    "fuel for all draws": Query("w", 40, 20, 40, 20, ENOUGH, 80),
    "one unit of fuel short": Query("w", 40, 20, 40, 20, ENOUGH, 59),
    "little fuel, cut at once": Query("w", 40, 20, 40, 20, ENOUGH, 20),
    "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40),
    "no package": Query("f", 30, 0, 30, 15, ENOUGH, 45),
    "small": Query("w", 4, 2, 4, 2, ENOUGH, 6)}
SELDOM: Final = ("the same, 200 unused keys", LARGEST, "no package")
COUNTED: Final = {"first": ("CA19F.Package", "report'45'at"), "new": ("CA22O.Use", "made'45'with"), "pruned": ("CA15E.Prune", "prune"), "walked": ("CA22O.Search", "walk"),
                  "ordinary": ("Kics.Runtime", "search"), "compared": ("CA18B.Hints", "among"), "bits": ("Kics.Runtime", "sameID"), "tested": ("CA15E.Prune", "at'45'most")}
Work = dict[str, int]


def work(program: counting.Program, request: str, want: str) -> Work:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != want:
        fail(f"{request}: the program prints {got!r}; expected {want!r}")
    text = counts.read_text()
    return {what: queries.entered(program, text, *place) for what, place in COUNTED.items()}


def requests() -> list[tuple[str, str, str]]:
    return [(case, client, demand) for case in CASES for client in CLIENTS for demand in DEMANDS if (client, demand) != ("f", "v")] + [(case, *ORDINARY) for case in CASES]


def counted(program: counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = requests()
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, text(CASES[j[0]], *j[1:]), accounts[j[0]][j[1]].printed(j[2])), jobs), strict=True))
    wrong = []
    for (case, client, demand), w in done.items():
        x, q = accounts[case][client], CASES[case]
        one, alone = done[case, "f", "a"], done[case, *ORDINARY]["ordinary"]
        if demand == "r":
            want = (0, 0, 0, alone)
        elif q.name == "f":                              # a second question is never needed there
            want = (0, 0, 0, alone * (2 if client == "f" and demand in "qg" else 1))
        else:
            settling = x.unknown and demand in "og"
            reports = 1 + (demand == "g" and x.unknown)
            if client == "f":
                reports += demand in "qg"
            elif demand == "v" and client in "ka" and x.keys <= q.fuel:
                reports = 0                              # the test comes first there, and settles it
            nodes = reports * one["pruned"]
            # What a landed settlement walks is walked by every client that has to settle.
            left = done[case, "f", "o"]["ordinary"] if accounts[case]["f"].unknown else done[case, "n", "o"]["ordinary"]
            want = (reports * (client == "f"), nodes, reports * (client != "f"), left if settling else 0)
        if (got := (w["first"], w["pruned"] + w["walked"], w["new"], w["ordinary"])) != want:
            wrong.append(f"{case}, {client}{demand}: {got}; expected {want}")
        if client != "f" and w["compared"]:
            wrong.append(f"{case}, {client}{demand}: {w['compared']} keys are compared with others")
    if wrong:
        fail("\n".join(wrong))
    yield "reports / nodes and hints of the pruned search / nodes of the search without hints / comparisons of keys / bits of keys compared, for " + ", ".join(DEMANDS.values())
    yield "query | client | told | " + " | ".join(DEMANDS.values())
    for case, account in accounts.items():
        for client, name in CLIENTS.items():
            cells = (done.get((case, client, demand)) for demand in DEMANDS)
            yield f"{case} | {name} | {account[client].verdict} | " + " | ".join("-" if w is None else f"{w['first'] + w['new']} / {w['pruned'] + w['walked']} / {w['ordinary']} / {w['compared']} / {w['bits']}" for w in cells)
        yield f"{case} | without a package | {account['f'].status} | nodes: {done[case, *ORDINARY]['ordinary']}"


# ---------------------------------------------------------------------------------------------------------------------
# Times

COLUMNS: Final = ("round", "case", "client", "demand", "elapsed s", "cpu s", "allocated MB", "live MB")
Place = tuple[str, str, str]
EMPTY: Final[Place] = ("nothing asked", "", "")          # what starting the program costs


def sampled(program: Path, accounts: dict[str, dict[str, Seen]], place: Place, options: tuple[str, ...] = ()) -> Sample:
    """One run, with its output compared."""
    case, client, demand = place
    request, want = (text(CASES[case], client, demand), accounts[case][client].printed(demand) + "\n") if client else ("", "")
    sample: Sample | None = timing.run(program, request, options)
    if sample is None or sample.output != want:
        fail(f"{case}, {client}{demand}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
    return sample


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    places = [EMPTY, *requests()]
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(COLUMNS)
        for turn in range(samples + 1):                  # first a warm-up
            for place in places if turn % 2 else reversed(places):
                sample = sampled(program, accounts, place)
                if turn:
                    table.writerow([turn, *place, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", ""])
    print(f"measured on {processor()}: {len(places)} requests, one warm-up and {samples} rounds, every output compared, none stopped", file=sys.stderr)


def live(program: Path, raw: Path) -> None:
    """Adds the live memory, which isn't timed. For the three queries that take longest memory is looked at after each megabyte,
    and otherwise after each 64 kB."""
    accounts = {case: seen(q) for case, q in CASES.items()}
    timed = [row for row in raw.read_text().splitlines() if not row.startswith("live,")]
    with raw.open("w", newline="") as file:
        file.write("\n".join(timed) + "\n")
        table = csv.writer(file, lineterminator="\n")
        for place in [EMPTY, *requests()]:
            sample = sampled(program, accounts, place, ("-G1", "-A1m" if place[0] in SELDOM else "-A64k", "-F0.01"))
            table.writerow(["live", *place, "", "", "", f"{sample.live:.3f}"])


def processor() -> str:
    return next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")


def table_of(raw: Path) -> None:
    timed: dict[Place, list[dict[str, str]]] = {}
    held: dict[Place, float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["client"], row["demand"])
            if row["round"] == "live":
                held[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)

    def cell(place: Place) -> str:
        if place not in timed:
            return "-"
        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {held[place]:.2f}"
    print(f"{len(timed)} requests, each timed {' or '.join(map(str, sorted({len(rows) for rows in timed.values()})))} times")
    print("ms: median (range); allocated MB; live MB\nnothing asked | " + cell(EMPTY))
    print("query | client | " + " | ".join(DEMANDS.values()))
    for case in CASES:
        for client, name in CLIENTS.items():
            print(f"{case} | {name} | " + " | ".join(cell((case, client, demand)) for demand in DEMANDS))
        print(f"{case} | without a package | - | - | - | {cell((case, *ORDINARY))} | - | -")


def copied(root: Path, *parts: str) -> None:
    for part in parts:
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))


def build(root: Path, *flags: str) -> Path:
    copied(root, "src", "clients", "ca24p")
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca24p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# ---------------------------------------------------------------------------------------------------------------------
# The migration

def checked(root: Path, module: str) -> str | None:
    """Agda's first complaint about a module, if it has one."""
    done = subprocess.run(["agda", *(("-i", "test/refused") if module.startswith("test/") else ()), module], cwd=root / "agda", capture_output=True, text=True)
    lines = [line for line in done.stdout.splitlines() if "error:" in line]
    return None if done.returncode == 0 else lines[0].split("/agda/", 1)[-1] if lines else done.stdout[-300:]


def users(root: Path, folder: str) -> list[str]:
    """The files in a folder of CA19F, and of the landed steps that are built on it."""
    steps = ("CA19F", "CA20F", "CA20H", "CA21K", "CA21L", "CA22L", "CA22O", "CA23Q")
    return [str(file.relative_to(root / "agda")) for step in steps for file in sorted((root / "agda" / folder / step).glob("*.agda"))]


def migrate() -> None:
    """Applies each of the two diffs to a copy, and checks every module that is above CA19F's package."""
    if (HERE / "clients" / "CA19F" / "Client.agda").exists():
        fail("migration.patch is adopted here (doc/trace/CA19F.md); run this at 8ebafa77, the commit of step CA24P")
    for name, what in (("migration.patch", "a module beside the package"), ("in-place.patch", "the package itself changed")):
        with tempfile.TemporaryDirectory() as place:
            root = Path(place)
            copied(root / "agda", "src", "clients", "test", "caf3")
            shutil.copy(HERE / "cleap-agda.agda-lib", root / "agda")
            subprocess.run(["patch", "-p1", "--quiet", "-i", str(HERE / "ca24p" / name)], cwd=root, check=True)
            found = {module: checked(root, module) for module in users(root, "clients")}
            refused = {module: checked(root, module) for module in users(root, "test/refused")}
        wrong = {module: why for module, why in found.items() if why}
        print(f"{name}, {what}: {len(found)} modules checked, {len(wrong)} fail")
        for why, times in Counter(wrong.values()).items():
            print(f"  {times} of them at {why}")
        print(f"  files that Agda must refuse: {len(refused)}, refused at a line of their own: {sum((why or '').startswith(module) for module, why in refused.items())}")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["live", file]:
            with tempfile.TemporaryDirectory() as name:
                live(build(Path(name), "-rtsopts"), Path(file).resolve())
        case ["migrate"]:
            migrate()
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca24p" / ".hpc")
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
