#!/usr/bin/env python3
"""Step CA27O: the repaired list against the installed client, compiled, compared, counted and measured (doc/reports/REPORT-CA27O.md). Run
by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27o/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27o/run.py record'                the same, but write agda/ca27o/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27o/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, and the live memory
    python3 agda/ca27o/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a search is step CA18B's. The landed queries are described in steps CA23Q, CA25A and CA27B, and this step's own ones here. How
often a function was entered is GHC's own count (`-fhpc`). The times are of a build without it. Everything runs on a copy.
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
RECORDED: Final = HERE / "ca27o" / "recorded.txt"
MALFORMED: Final = ("wi--q 1 1 1 1 1", "wi--q 1 1 1 1 1 1 1", "xi--q 1 1 1 1 1 1", "wi-xq 1 1 1 1 1 1", "wsbzq 1 1 1 1 1 1", "wsxxq 1 1 1 1 1 1", "wnbxq 1 1 1 1 1 1", "wsbxr 1 1 1 1 1 1", "wsbxk 1 1 1 1 1 1", "wsb")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27o: {message}")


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
chains: Final = landed("ca27b")                          # `bundle`
pruning: Final = wide.pruning                            # step CA18B's account of the pruned search
parting.pruning = chains.pruning = pruning               # each of them has loaded its own copy, and the classes must be the same
ENOUGH: Final[int] = wide.ENOUGH


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

@dataclass(frozen=True)
class Query:
    """The numbers are t, u, b and c, as `CA27O.Program` has them."""
    name: str
    t: int
    u: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, client: str, demand: str) -> str:
        return f"{self.name}{client}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"

    def guard(self) -> pruning.Guard:
        Var, Plus, up_to = pruning.Var, pruning.Plus, pruning.up_to
        first, second = (False,), (False, True)
        match self.name:
            case "w" | "c" | "d":
                return wide.guard_of(wide.Query(self.name, self.t, self.u, self.b, self.c, self.budget, self.fuel))
            case "b":
                return chains.guard_of(chains.Query("b", (self.b, self.t, self.c)))
            case "a":
                x, y = up_to(first, self.b), up_to(second, self.c)
                return pruning.Guard(Plus(Var(0), Plus(Var(1), Var(0))), self.t, (x, y), (x, y))
            case "z":
                w = up_to(first, self.u)
                return pruning.Guard(pruning.Nil(), self.t, (w,), (w, w))
            case "f":
                x = pruning.Choice((True,), up_to(first, self.b), up_to(second, self.c))
                return pruning.Guard(Plus(Var(0), Var(0)), self.t, (x,), (x, x))
        return parting.guard_of(parting.Query(self.name, self.t, self.u, self.b, self.budget, self.fuel))


NAMES: Final = {"w": "an unused draw", "c": "a draw for the answer only", "d": "a number computed from a draw", "b": "a dependent draw", "a": "x, y, x in the sum", "z": "an empty sum",
                "f": "keys on different branches", "l": "CA25A, late", "t": "late, twice", "e": "early", "u": "spare", "h": "shown"}
INSTALLED: Final = "i--"
MODES: Final = {"e": "exact", "s": "improved"}


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    verdicts: dict[str, str]                             # by the first letter of the client
    keys: tuple[int, int, int]                           # of all draws, of the sum, and with one more
    visits: tuple[int, int]                              # of the installed search, and of the repaired one
    skips: int

    def printed(self, client: str, demand: str) -> str:
        listed, said = "".join(f" ({x},{y})" for x, y in self.found), self.verdicts[client[0]]
        match demand:
            case "q":
                return f"{listed} {said}"
            case "g":
                return f"{listed} {said}" + (f", settled as {self.status}" if said.startswith("unknown") else "")
            case "o" | "r":
                return self.status + listed
        fail(f"no demand {demand}")


def seen(q: Query) -> Seen:
    guard = q.guard()
    lists = parting.lists(guard)
    whole = pruning.go(guard, q.fuel, None)
    status = pruning.status(whole.cut)
    long, led = (pruning.go(guard, q.fuel, pruning.Solver(lists[some], q.budget)) for some in "fm")
    verdicts = {"i": wide.verdict(long, lists["f"], q.fuel).split(":")[0], "e": wide.verdict(led, lists["f"], q.fuel), "s": wide.verdict(led, lists["s"], q.fuel)}
    if any(report.found != whole.found for report in (long, led)) or any(v.split(":")[0] not in ("unknown", status) for v in verdicts.values()):
        fail(f"{q}: the account disagrees with itself")
    return Seen(tuple(whole.found), status, verdicts, (len(lists["f"]), len(lists["s"]), len(lists["m"])), (long.visits, led.visits), len(led.skips))


def grid() -> Iterator[Query]:
    for budget in (0, 1, 2, 3, ENOUGH):
        for name in "lteuh":
            yield from (Query(name, t, n, a, 0, budget, fuel) for n in range(4) for a in range(1, 3) for t in range(5) for fuel in range(5))
        for b in range(3):
            for c in range(3):
                for t in range(b + 2 * c + 2):
                    yield from (Query(name, t, u, b, c, budget, fuel) for name in "wc" for u in range(3) for fuel in range(b + c + u + 2))
                yield from (Query("a", t, 0, b, c, budget, fuel) for t in range(2 * b + c + 2) for fuel in range(b + c + 2))
                yield from (Query("f", t, 0, b, c, budget, fuel) for t in range(2 * max(b, c) + 2) for fuel in range(b + c + 3))
                if c < 2:
                    yield from (Query("b", t, 0, b, c, budget, fuel) for t in range(8) for fuel in range(6))
        for b in range(4):
            yield from (Query("d", t, 0, b, 0, budget, fuel) for t in range(4 * b + 5) for fuel in range(b + 2))
        yield from (Query("z", t, u, 0, 0, budget, fuel) for t in range(2) for u in range(4) for fuel in range(5))


ASKED: Final = [*((INSTALLED, demand) for demand in "qogr"), *((f"{mode}{index}{first}", "q") for mode in MODES for index in "ngvb" for first in "lwx"),
                *((f"{mode}{rest}", demand) for mode in MODES for rest in ("bx", "nw") for demand in "og")]
PARTS: Final = 32                                        # the requests, dealt out to this many runs of the program


def compared(program: wide.counting.Program) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(q.text(*asked), x.printed(*asked)) for q, x in zip(queries, accounts, strict=True) for asked in ASKED]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for part, lines in zip(parts, printed, strict=True):
        for (request, want), got in zip(part, lines, strict=True):
            if got != want:
                fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "query | asked | known to the installed client | exact: other than installed | improved: lost | improved: gained | gained and exhausted | the repaired search visits fewer / more nodes"
    for name, words in NAMES.items():
        some = [x for q, x in zip(queries, accounts, strict=True) if q.name == name]
        row: Counter[str] = Counter()
        for x in some:
            old, exact, new = (x.verdicts[c].split(":")[0] for c in "ies")
            row["known"] += old != "unknown"
            row["other"] += exact != old
            row["lost"] += old != "unknown" and new != old
            row["gained"] += old == "unknown" and new != "unknown"
            row["exhausted"] += old == "unknown" and new == "exhausted"
            row["fewer"] += x.visits[1] < x.visits[0]
            row["more"] += x.visits[1] > x.visits[0]
        if row["other"] or row["lost"]:
            fail(f"{words}: {row}")
        yield f"{words} | {len(some)} | " + " | ".join(str(row[c]) for c in ("known", "other", "lost", "gained", "exhausted")) + f" | {row['fewer']} / {row['more']}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "unused draw, fuel for the sum": Query("w", 40, 20, 40, 20, ENOUGH, 60), "the same, 200 unused keys": Query("w", 40, 200, 40, 20, ENOUGH, 60),
    "the same, too little fuel": Query("w", 40, 20, 40, 20, ENOUGH, 59), "x, y, x": Query("a", 60, 0, 40, 40, ENOUGH, 80), "empty sum, 60 keys": Query("z", 0, 60, 0, 0, ENOUGH, 60),
    "sum without keys, refuted": Query("w", 1, 200, 0, 0, ENOUGH, 60), "different branches": Query("f", 40, 0, 60, 60, ENOUGH, 61), "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40),
    "first key not in the sum": Query("u", 6, 80, 2, 0, ENOUGH, 90), "small": Query("w", 4, 2, 4, 2, ENOUGH, 6)}
CLIENTS: Final = {INSTALLED: "installed", "ebx": "exact, both indexes", "snw": "improved, no index", "sbl": "improved, both, key from the list", "sbw": "improved, both, key by a walk", "sbx": "improved, both, key by an index"}
DEMANDS: Final = {"q": "quick", "g": "quick, then settled if unknown", "qqq": "quick, three times"}
COUNTED: Final = {"searches": ("CA22O.Use", "made'45'with"), "nodes": ("CA22O.Search", "walk"), "ordinary": ("Kics.Runtime", "search"), "compared": ("Kics.Runtime", "sameID"),
                  "found": ("CA19G.Index", "find"), "inserted": ("CA19G.Index", "insert")}
Work = dict[str, int]


def lines(q: Query, client: str, demands: str) -> list[str]:
    return [q.text(client, d) for d in demands]


def counts_of(program: wide.counting.Program, q: Query, x: Seen, client: str, demands: str) -> Work:
    file = program.path.parent / f"{q.text(client, demands).replace(' ', '-')}.tix"
    want = [x.printed(client, d) for d in demands]
    if (got := program.ask(lines(q, client, demands), file)) != want:
        fail(f"{q}, {client}: the program prints {got!r}; expected {want!r}")
    text = file.read_text()
    file.unlink()
    return {what: wide.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: wide.counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(case, client, demands) for case in CASES for client in CLIENTS for demands in DEMANDS]
    with ThreadPoolExecutor(4) as pool:
        done = dict(zip(jobs, pool.map(lambda j: counts_of(program, CASES[j[0]], accounts[j[0]], j[1], j[2]), jobs), strict=True))
    yield "searches with a solver / calls of them / calls of the ordinary search / comparisons of keys, in bits / steps in an index, looking / putting in"
    yield "query | keys of all draws, of the sum, with one more | client | told | " + " | ".join(DEMANDS.values())
    for case, x in accounts.items():
        for client, name in CLIENTS.items():
            told = x.verdicts[client[0]]
            for demands in DEMANDS:
                want = len(demands) + (demands == "g" and told.startswith("unknown"))
                if (got := done[case, client, demands]["searches"]) != want:
                    fail(f"{case}, {client}, {demands}: {got} searches, expected {want}")
            yield " | ".join((case, ", ".join(map(str, x.keys)), name, told, *(" / ".join(str(done[case, client, demands][c]) for c in COUNTED) for demands in DEMANDS)))


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

Place = tuple[str, str, str]
PLACES: Final[list[Place]] = [*((case, client, demands) for case in CASES for client in CLIENTS for demands in DEMANDS), *((case, INSTALLED, "r") for case in CASES)]


def sampled(program: Path, accounts: dict[str, Seen], place: Place, options: tuple[str, ...] = ()) -> wide.timing.Sample:
    case, client, demands = place
    sample = wide.timing.run(program, "\n".join(lines(CASES[case], client, demands)), options)
    if sample is None or sample.output != "".join(accounts[case].printed(client, d) + "\n" for d in demands):
        fail(f"{place}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
    return sample


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "client", "demand", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for place in PLACES if turn % 2 else reversed(PLACES):
                sample = sampled(program, accounts, place)
                if turn:
                    table.writerow([turn, *place, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", ""])
        for place in PLACES:                             # memory is looked at after each 64 kB, so this isn't timed
            table.writerow(["live", *place, "", "", "", f"{sampled(program, accounts, place, ('-G1', '-A64k', '-F0.01')).live:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(PLACES)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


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
        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {held[place]:.2f}"
    print("ms: median (range); allocated MB; largest live MB\nquery | client | " + " | ".join(DEMANDS.values()))
    for case in CASES:
        for client, name in CLIENTS.items():
            print(f"{case} | {name} | " + " | ".join(cell((case, client, demands)) for demands in DEMANDS))
        print(f"{case} | without a package, settled | {cell((case, INSTALLED, 'r'))}")


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca27o"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca27o", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca27o" / ".hpc")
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
