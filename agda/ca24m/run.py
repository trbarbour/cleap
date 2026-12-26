#!/usr/bin/env python3
"""Step CA24M: what it costs to settle an unknown status with CA19F and CA20F as they landed, compared, counted and measured
(doc/reports/REPORT-CA24M.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24m/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24m/run.py record'                the same, but write agda/ca24m/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24m/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24m/run.py live <raw.csv>'        live megabytes, added to the same file
    python3 agda/ca24m/run.py table <raw.csv>                                            the summary, from the raw samples

The numbers of the queries and what a hint says are step CA18B's account. The tree, the search with a solver and the searches that
settle a status are written here once more, because a settling search starts inside the tree. How often a function was entered is
GHC's own count (`-fhpc`), as in step CA19H, with a process for each request. The times are of a build without it. Everything runs
on a copy.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca24m" / "recorded.txt"
MALFORMED: Final = ("wsq 1 1 1 1 1", "wsq 1 1 1 1 1 1 1", "xsq 1 1 1 1 1 1", "wxq 1 1 1 1 1 1", "wsx 1 1 1 1 1 1", "fsk 1 1 1 1 1 1", "ws")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24m: {message}")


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
gathered: Final = landed("ca21l")                        # the generator's supplies
pruning: Final = counting.pruning                        # step CA18B's account of the numbers and the hints
ENOUGH: Final[int] = counting.ENOUGH
Key = tuple[bool, ...]


class Sample(Protocol):
    """What `timing.run` tells of a process."""
    output: str
    elapsed: float
    cpu: float
    allocated: float
    live: float


# ---------------------------------------------------------------------------------------------------------------------
# The queries

@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, client: str, demand: str) -> str:
        return f"{self.name}{client}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"


def weighed(x: pruning.Number, whole: pruning.Number) -> pruning.Number:
    """`weigh a (a + 1)`: two for each unit of the second argument, one more, and then `a`, which is read again."""
    match x:
        case pruning.Numeral(value):
            return pruning.More(2 * (value + 1) + 1, whole)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, weighed(off, whole), weighed(on, whole))
    fail("not a number of `upTo`")


def guard_of(q: Query) -> pruning.Guard:
    draw, Var, Plus = pruning.up_to, pruning.Var, pruning.Plus
    x = draw(gathered.FIRST, q.b)
    if q.name == "d":
        y = weighed(x, x)
        return pruning.Guard(Plus(Var(3), Var(2)), q.t, (*map(pruning.Numeral, (q.b, q.t)), x, y), (x, y))
    w, y = draw(gathered.SECOND, q.u), draw(gathered.THIRD, q.c)
    env = (*map(pruning.Numeral, (q.t, q.u, q.b, q.c)), x, w, y)
    return pruning.Guard(Plus(Var(4), Plus(Var(6), Var(6))), q.t, env, (x, y if q.name == "w" else w))


def sum_keys(guard: pruning.Guard) -> tuple[Key, ...]:
    places = {i for i in pruning.items(guard.total) if i is not None}
    return tuple(dict.fromkeys(k for i in places for k in pruning.keys(guard.env[i])))


def draw_keys(guard: pruning.Guard) -> tuple[Key, ...]:
    return tuple(dict.fromkeys(k for a in guard.env for k in pruning.keys(a)))


# ---------------------------------------------------------------------------------------------------------------------
# The tree of a query, made where it is walked

@dataclass(frozen=True)
class Answer:
    value: tuple[int, int]


@dataclass(frozen=True)
class NoAnswer:
    pass


@dataclass(frozen=True)
class Either:
    key: Key
    off: "Later"
    on: "Later"


@dataclass(frozen=True)
class Hint:
    bits: pruning.Bits | None                            # what every success below needs, or that there is none
    rest: "Later"


Node = Answer | NoAnswer | Either | Hint
Later = Callable[[], Node]


def read(a: pruning.Number, value: int, then: Callable[[int], Node]) -> Node:
    match a:
        case pruning.Numeral(by):
            return then(value + by)
        case pruning.More(by, of):
            return read(of, value + by, then)
        case pruning.Choice(key, off, on):
            return Either(key, lambda: read(off, value, then), lambda: read(on, value, then))
    return NoAnswer()


def tree_of(guard: pruning.Guard) -> Node:
    order = pruning.items(guard.total)

    def pay(place: int, left: int | None) -> Node:
        if place == len(order):
            if left != 0:
                return NoAnswer()
            return read(guard.pair[0], 0, lambda x: read(guard.pair[1], 0, lambda y: Answer((x, y))))
        return Hint(pruning.needed(guard.env, left, order[place:]), lambda: read(guard.env[order[place]], 0, lambda v: pay(place + 1, None if left is None or left < v else left - v)))
    return pay(0, guard.target)


def product(q: Query) -> Node:
    """`x * y`, without a package: `y` is read in the product only if `x` isn't 0, and otherwise for the answer."""
    x, y = pruning.up_to(gathered.FIRST, q.b), pruning.up_to(gathered.SECOND, q.c)

    def times(a: int) -> Node:
        if a == 0:
            return read(y, 0, lambda b: Answer((0, b))) if q.t == 0 else NoAnswer()
        return read(y, 0, lambda b: Answer((a, b)) if a * b == q.t else NoAnswer())
    return read(x, 0, times)


@dataclass(frozen=True)
class Skip:
    fuel: int
    state: dict[Key, bool]
    subtree: Later


@dataclass
class Walk:
    found: list[tuple[int, int]] = field(default_factory=list)
    cut: bool = False
    skips: list[Skip] = field(default_factory=list)
    nodes: int = 0                                       # answers, failures and choices that were visited
    hints: int = 0                                       # hints that were met, each before what comes behind it


def walk(tree: Node, fuel: int, state: dict[Key, bool], solver: pruning.Solver | None) -> Walk:
    """The reference without a solver, and with one the pruned search."""
    out = Walk()
    Bound = tuple[Key, bool]

    def enter(later: Later, fuel: int, state: dict[Key, bool], known: dict[Key, bool], owed: tuple[Bound, ...]) -> None:
        if solver:
            known = dict(known)
            done, owed = owed[:solver.budget], owed[solver.budget:]
            if any(known.setdefault(key, b) != b for key, b in done):
                out.skips.append(Skip(fuel, state, later))
                return
        go(later(), fuel, state, known, owed)

    def go(node: Node, fuel: int, state: dict[Key, bool], known: dict[Key, bool], owed: tuple[Bound, ...]) -> None:
        while isinstance(node, Either) and node.key in state:
            out.nodes += 1
            node = node.on() if state[node.key] else node.off()
        if isinstance(node, Hint):
            out.hints += 1
            some: tuple[Bound, ...] = ()
            if solver and solver.unknowns:
                some = ((solver.unknowns[0], True), (solver.unknowns[0], False)) if node.bits is None else tuple(bit for bit in node.bits if bit[0] in solver.unknowns)
            enter(node.rest, fuel, state, known, owed + some)
            return
        out.nodes += 1
        if isinstance(node, Answer):
            out.found.append(node.value)
        elif isinstance(node, Either):
            if fuel == 0:
                out.cut = True
                return
            for b, branch in ((False, node.off), (True, node.on)):
                enter(branch, fuel - 1, {**state, node.key: b}, known, owed + (((node.key, b),) if solver and node.key in solver.unknowns else ()))
    go(tree, fuel, state, {}, ())
    return out


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed, and the work behind it

CLIENTS: Final = {"f": "CA19F", "n": "CA20F, no evidence", "a": "CA20F, all draws", "s": "CA20F, the sum's keys"}
DEMANDS: Final = {"a": "answers", "j": "verdict", "q": "both", "o": "settled", "g": "both, then settled", "h": "the same from one report"}
ORDINARY: Final = ("f", "r")                            # the search without any package, asked once for each query


@dataclass(frozen=True)
class Seen:
    """What a client knows of a query."""
    found: tuple[tuple[int, int], ...]
    status: str
    verdict: str
    pruned: int                                          # nodes of the search with a solver
    hints: int                                           # and the hints that it meets
    skips: int
    owed: int                                            # skipped subtrees whose test fails
    settling: int                                        # nodes of the searches that settle them, up to the first cut
    ordinary: int                                        # nodes of the search without a package

    def printed(self, demand: str) -> str:
        listed = "".join(f" ({x},{y})" for x, y in self.found)
        three = f"{listed} {self.verdict} / {self.status}"
        return {"a": listed, "j": self.verdict, "q": f"{listed} {self.verdict}", "o": self.status + listed, "r": self.status + listed, "g": three, "h": three, "w": f"{self.owed} of {self.skips}"}[demand]


def seen(q: Query) -> dict[str, Seen]:
    if q.name == "f":
        whole = walk(product(q), q.fuel, {}, None)       # its answers and status only: the program reads `y` again for each unit of `x`
        status = pruning.status(whole.cut)
        return dict.fromkeys(CLIENTS, Seen(tuple(whole.found), status, status, 0, 0, 0, 0, 0, 0))
    guard = guard_of(q)
    tree, of_sum, of_all = tree_of(guard), sum_keys(guard), draw_keys(guard)
    whole = walk(tree, q.fuel, {}, None)
    reports = {keys: walk(tree, q.fuel, {}, pruning.Solver(keys, q.budget)) for keys in (of_sum, of_all)}
    for keys, mine in reports.items():                   # step CA18B's account of the same search
        other = pruning.go(guard, q.fuel, pruning.Solver(keys, q.budget))
        if (mine.found, mine.cut, len(mine.skips)) != (other.found, other.cut, len(other.skips)) or mine.found != whole.found:
            fail(f"{q}: the accounts disagree")

    def of(keys: tuple[Key, ...], counts: tuple[Key, ...] | None) -> Seen:
        report = reports[keys]
        failing = [s for s in report.skips if counts is None or sum(k not in s.state for k in counts) > s.fuel]
        cut, settling = report.cut, 0
        for s in failing:
            if not cut:
                again = walk(s.subtree(), s.fuel, s.state, None)
                cut, settling = again.cut, settling + again.nodes
        if cut != whole.cut:
            fail(f"{q}: the account settles a wrong status")
        verdict = "cut" if report.cut else "exhausted" if not failing else "unknown: no evidence" if counts is None else "unknown: too little fuel"
        return Seen(tuple(whole.found), pruning.status(cut), verdict, report.nodes, report.hints, len(report.skips), len(failing), settling, whole.nodes)
    clients = {"f": of(of_all, of_all), "n": of(of_sum, None), "a": of(of_sum, of_all), "s": of(of_sum, of_sum)}
    for x in clients.values():                           # pruning puts the work off, and settling does all of it
        if x.owed == x.skips and x.status == "exhausted" and x.pruned + x.settling != whole.nodes:
            fail(f"{q}: {x.pruned} and {x.settling} nodes; the ordinary search has {whole.nodes}")
        if x.owed not in (0, x.skips):
            fail(f"{q}: the test holds for some of the skipped subtrees only")
    return clients


def grid() -> Iterator[Query]:
    for budget in (0, 1, ENOUGH):
        for name in "wc":
            for u in range(3):
                for b in range(4):
                    for c in range(3):
                        for t in range(b + 2 * c + 2):
                            for fuel in range(b + c + u + 2):
                                yield Query(name, t, u, b, c, budget, fuel)
        for b in range(5):
            for t in range(4 * b + 5):
                for fuel in range(b + 2):
                    yield Query("d", t, 0, b, 0, budget, fuel)
        for b in range(4):
            for c in range(3):
                for t in range(b * c + 2):
                    for fuel in range(b + c + 2):
                        yield Query("f", t, 0, b, c, budget, fuel)


PARTS: Final = 32                                        # the comparison's requests, dealt out to this many runs of the program


def compared(program: counting.Program) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(q.text(client, demand), x[client].printed(demand)) for q, x in zip(queries, accounts, strict=True) for client in CLIENTS for demand in (*DEMANDS, *("w" if q.name != "f" else ""), *("r" if client == "f" else ""))]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, printed, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "query | asked | with skipped subtrees | then for each client: unknown, of these settled as exhausted and as cut"
    for name in "wcdf":
        some = [x for q, x in zip(queries, accounts, strict=True) if q.name == name]
        cells = []
        for client in CLIENTS:
            said = Counter(x[client].status for x in some if x[client].verdict.startswith("unknown"))
            cells.append(f"{said.total()}, {said['exhausted']}, {said['cut']}")
        yield " | ".join(map(str, (name, len(some), sum(x["s"].skips > 0 for x in some), *cells)))


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "nothing skipped, 200 unused keys": Query("w", 0, 200, 0, 0, ENOUGH, 60),
    "no budget, so nothing skipped": Query("w", 40, 20, 40, 20, 0, 60),
    "all refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60),
    "partly refuted": Query("w", 40, 20, 40, 20, ENOUGH, 60),
    "partly refuted, twice the size": Query("w", 80, 20, 80, 40, ENOUGH, 120),
    "one unit of fuel short": Query("w", 40, 20, 40, 20, ENOUGH, 59),
    "little fuel, cut at once": Query("w", 40, 20, 40, 20, ENOUGH, 20),
    "a skipped subtree cuts": Query("w", 81, 20, 40, 20, ENOUGH, 59),
    "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40),
    "repeated keys, one unit short": Query("d", 83, 0, 40, 0, ENOUGH, 39),
    "no package": Query("f", 30, 0, 30, 15, ENOUGH, 45),
    "small": Query("w", 4, 2, 4, 2, ENOUGH, 6)}
LARGEST: Final = "partly refuted, twice the size"
COUNTED: Final = {"first": ("CA19F.Package", "report'45'at"), "second": ("CA20F.Use", "report'45'with"), "pruned": ("CA15E.Prune", "prune"), "reference": ("Kics.Runtime", "search")}
Work = dict[str, int]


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


def work(program: counting.Program, request: str, want: str) -> Work:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != want:
        fail(f"{request}: the program prints {got!r}; expected {want!r}")
    text = counts.read_text()
    return {what: entered(program, text, *place) for what, place in COUNTED.items()}


def reports_of(client: str, demand: str, account: Seen) -> int:
    """How many reports a request makes. CA19F makes one for each part that is wanted (step CA21K repairs that)."""
    return 1 + (client == "f" and demand in "qg") + (demand == "g" and account.verdict.startswith("unknown"))


def counted(program: counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(case, client, demand) for case in CASES for client in CLIENTS for demand in DEMANDS] + [(case, *ORDINARY) for case in CASES]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, CASES[j[0]].text(*j[1:]), accounts[j[0]][j[1]].printed(j[2])), jobs), strict=True))
    alone = {case: done[case, "f", "a"]["reference"] for case in CASES}      # one ordinary search, where there is no package
    wrong = []
    for (case, client, demand), w in done.items():
        x = accounts[case][client]
        entries = x.pruned + x.hints                     # `prune` is entered for a hint too
        reports = reports_of(client, demand, x) if entries and demand != "r" else 0
        reference = x.ordinary if entries and demand == "r" else (x.settling if demand in "ogh" else 0) if entries else alone[case] * (2 if demand in "qg" else 1)
        if (w["first"] + w["second"], w["pruned"], w["reference"]) != (reports, reports * entries, reference):
            wrong.append(f"{case}, {client}{demand}: {w}; expected {reports} reports, {reports * entries} and {reference} nodes")
    if wrong:
        fail("\n".join(wrong))
    yield "for each client: the verdict / the settled status; skipped subtrees owed; nodes of the pruned search; nodes of the settling searches"
    yield "query | " + " | ".join(CLIENTS.values()) + " | nodes of the search without a package"
    for case, account in accounts.items():
        yield f"{case} | " + " | ".join(f"{x.verdict} / {x.status}; {x.owed} of {x.skips}; {x.pruned}; {x.settling}" for x in account.values()) + f" | {done[case, *ORDINARY]['reference']}"
    yield "reports / nodes and hints of the pruned search / nodes of the ordinary one, for: " + ", ".join(DEMANDS.values())
    yield "query | " + " | ".join(CLIENTS.values())
    for case in CASES:
        yield f"{case} | " + " | ".join(", ".join(f"{w['first'] + w['second']}/{w['pruned']}/{w['reference']}" for w in (done[case, client, d] for d in DEMANDS)) for client in CLIENTS)


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, client, demand) for case in CASES for client in CLIENTS for demand in DEMANDS] + [(case, *ORDINARY) for case in CASES]


COLUMNS: Final = ("round", "case", "client", "demand", "elapsed s", "cpu s", "allocated MB", "live MB")
EMPTY: Final = ("nothing asked", "", "")                 # what starting the program costs


def sampled(program: Path, accounts: dict[str, dict[str, Seen]], place: tuple[str, str, str], options: tuple[str, ...] = ()) -> Sample:
    """One run, with its output compared."""
    case, client, demand = place
    request, want = (CASES[case].text(client, demand), accounts[case][client].printed(demand) + "\n") if client else ("", "")
    sample = timing.run(program, request, options)
    if sample is None or sample.output != want:
        fail(f"{case}, {client}{demand}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
    return sample


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(COLUMNS)
        for turn in range(samples + 1):                  # first a warm-up
            for place in [EMPTY, *TIMED] if turn % 2 else reversed([EMPTY, *TIMED]):
                sample = sampled(program, accounts, place)
                if turn:
                    table.writerow([turn, *place, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", ""])
    print(f"measured on {processor()}: {len(TIMED)} requests and the empty one, one warm-up and {samples} rounds, every output compared, none stopped", file=sys.stderr)


def live(program: Path, raw: Path) -> None:
    """Adds the live memory, which isn't timed. For the largest query memory is looked at after each megabyte, and otherwise after
    each 64 kB, which would take that query more than a minute for a request."""
    accounts = {case: seen(q) for case, q in CASES.items()}
    timed = [row for row in raw.read_text().splitlines() if not row.startswith("live,")]
    with raw.open("w", newline="") as file:
        file.write("\n".join(timed) + "\n")
        table = csv.writer(file, lineterminator="\n")
        for place in [EMPTY, *TIMED]:
            sample = sampled(program, accounts, place, ("-G1", "-A1m" if place[0] == LARGEST else "-A64k", "-F0.01"))
            table.writerow(["live", *place, "", "", "", f"{sample.live:.3f}"])


def processor() -> str:
    return next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str, str], list[dict[str, str]]] = {}
    live: dict[tuple[str, str, str], float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["client"], row["demand"])
            if row["round"] == "live":
                live[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)

    def cell(place: tuple[str, str, str]) -> str:
        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {live[place]:.2f}"
    print(f"{len(timed)} requests, each timed {' or '.join(map(str, sorted({len(rows) for rows in timed.values()})))} times")
    print("ms: median (range); allocated MB; live MB\nnothing asked | " + cell(("nothing asked", "", "")))
    print("query | client | " + " | ".join(DEMANDS.values()))
    for case in CASES:
        for client, name in CLIENTS.items():
            print(f"{case} | {name} | " + " | ".join(cell((case, client, demand)) for demand in DEMANDS))
        print(f"{case} | no package | - | - | - | " + cell((case, *ORDINARY)) + " | - | -")


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca24m"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca24m", capture_output=True, text=True)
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
        case ["live", file]:
            with tempfile.TemporaryDirectory() as name:
                live(build(Path(name), "-rtsopts"), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca24m" / ".hpc")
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
