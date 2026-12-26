#!/usr/bin/env python3
"""Step CA22O: one report, two indexes and the shorter key list together, compiled, compared, counted and measured (doc/reports/REPORT-CA22O.md). Run by hand;
the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22o/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22o/run.py record'                the same, but write agda/ca22o/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22o/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca22o/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a search is step CA18B's. The queries and what each kind of evidence says are written here once more. How often a
function was entered is GHC's own count (`-fhpc`), as in step CA19H, with a process for each request. The times are of a build
without it. Everything runs on a copy.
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
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca22o" / "recorded.txt"
MALFORMED: Final = ("wbsq 1 1 1 1 1", "wbsq 1 1 1 1 1 1 1", "xbsq 1 1 1 1 1 1", "wxsq 1 1 1 1 1 1", "wbxq 1 1 1 1 1 1", "wbsx 1 1 1 1 1 1", "wtso 1 1 1 1 1 1", "wbs")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22o: {message}")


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
gathered: Final = landed("ca21l")                         # the account of gathering keys
pruning: Final = counting.pruning                        # step CA18B's account of the pruned search
ENOUGH: Final[int] = counting.ENOUGH
Key = tuple[bool, ...]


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

    def text(self, way: str, evidence: str, demand: str) -> str:
        return f"{self.name}{way}{evidence}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"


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


def once(met: Iterator[Key]) -> tuple[Key, ...]:
    return tuple(dict.fromkeys(met))


def sum_met(guard: pruning.Guard) -> tuple[Key, ...]:
    """The keys of each number that the sum reads, at the last place where it is read."""
    places = [i for i in pruning.items(guard.total) if i is not None]
    return tuple(k for n, i in enumerate(places) if i not in places[n + 1:] for k in pruning.keys(guard.env[i]))


def draws_met(guard: pruning.Guard) -> tuple[Key, ...]:
    return tuple(k for a in guard.env for k in pruning.keys(a))


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

EVIDENCE: Final = {"n": "no evidence", "a": "all draws", "s": "the sum's keys"}
WAYS: Final = {"c": "CA20F", "p": "one report", "g": "and keys gathered with an index", "i": "and an index for the solver", "b": "and both", "t": "both, two reports"}


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    verdicts: dict[str, str]                             # by evidence, from a test of each skipped subtree
    skips: int
    keys: dict[str, int]                                 # how many are counted
    met: dict[str, tuple[Key, ...]]                      # the keys met on the way, by the list that is gathered

    def printed(self, way: str, evidence: str, demand: str) -> str:
        said, listed = self.verdicts[evidence], "".join(f" ({x},{y})" for x, y in self.found)
        return {"a": listed, "j": said, "q": f"{listed} {said}", "r": said + listed, "o": self.status + listed}[demand]


def verdict(report: pruning.Report, counted: tuple[Key, ...] | None, fuel: int) -> str:
    """A test for each skipped subtree, as CA20F has it."""
    if report.cut:
        return "cut"
    if not report.skips:
        return "exhausted"
    if counted is None:
        return "unknown: no evidence"
    return "exhausted" if all(sum(k not in dict(s.state) for k in counted) <= s.fuel for s in report.skips) else "unknown: too little fuel"


def area(q: Query) -> Seen:
    """`x * y`, the ordinary route: `y` is read in the product only if `x` isn't 0, and otherwise for the answer."""
    ended, found = True, []
    for first in counting.draw(q.b, q.fuel):
        if first is None:
            ended = False
            continue
        x, left = first
        if x == 0 and q.t != 0:
            continue
        for second in counting.draw(q.c, left):
            if second is None:
                ended = False
            elif x * second[0] == q.t:
                found.append((x, second[0]))
    status = pruning.status(not ended)
    return Seen(tuple(found), status, dict.fromkeys(EVIDENCE, status), 0, dict.fromkeys(EVIDENCE, 0), {"a": (), "s": ()})


def seen(q: Query) -> Seen:
    if q.name == "f":
        return area(q)
    guard = guard_of(q)
    met = {"a": draws_met(guard), "s": sum_met(guard)}
    keys = {what: tuple(gathered.kept(list(some))) for what, some in met.items()}
    whole, short = pruning.go(guard, q.fuel, None), pruning.go(guard, q.fuel, pruning.Solver(keys["s"], q.budget))
    said = {evidence: verdict(short, keys.get(evidence), q.fuel) for evidence in EVIDENCE}
    status = pruning.status(whole.cut)
    if whole.found != short.found or any(not v.startswith("unknown") and v != status for v in said.values()):
        fail(f"{q}: the account disagrees with itself")
    return Seen(tuple(whole.found), status, said, len(short.skips), {"n": 0, "a": len(keys["a"]), "s": len(keys["s"])}, met)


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
ASKED: Final = [(way, evidence, demand) for way, demands in (("c", "qo"), ("p", "qo"), ("g", "qo"), ("i", "qo"), ("b", "ajqro"), ("t", "qr")) for evidence in EVIDENCE for demand in demands]


def compared(program: counting.Program) -> Iterator[str]:
    tix = program.path.parent / "grid.tix"
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(q.text(*asked), x.printed(*asked)) for q, x in zip(queries, accounts, strict=True) for asked in ASKED]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, printed, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), tix) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "query | asked | with skipped subtrees | verdicts by all draws: exhausted, cut, unknown | by the sum's keys"
    for name in "wcdf":
        some = [x for q, x in zip(queries, accounts, strict=True) if q.name == name]
        cells = []
        for evidence in "as":
            said = Counter(x.verdicts[evidence].split(":")[0] for x in some)
            cells.append(", ".join(str(said[v]) for v in ("exhausted", "cut", "unknown")))
        yield " | ".join(map(str, (name, len(some), sum(x.skips > 0 for x in some), *cells)))


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "different keys": Query("w", 40, 20, 40, 20, ENOUGH, 60), "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40),
    "many unused": Query("w", 40, 200, 40, 20, ENOUGH, 60), "refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60),
    "weak guard": Query("c", 3, 60, 2, 2, ENOUGH, 64), "no budget": Query("w", 40, 20, 40, 20, 0, 60),
    "small": Query("w", 4, 2, 4, 2, ENOUGH, 6), "tiny": Query("w", 1, 1, 1, 1, ENOUGH, 2), "small, repeated": Query("d", 11, 0, 4, 0, ENOUGH, 4),
    "no package": Query("f", 30, 0, 30, 15, ENOUGH, 45)}
COUNTED: Final = {"landed": ("CA20F.Use", "report'45'with"), "made": ("CA22O.Use", "made'45'with"), "pruned": ("CA15E.Prune", "prune"), "walked": ("CA22O.Search", "walk"),
                  "ordinary": ("Kics.Runtime", "search"), "compared": ("CA18B.Hints", "among"), "bits": ("Kics.Runtime", "sameID"),
                  "found": ("CA19G.Index", "find"), "inserted": ("CA19G.Index", "insert")}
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


def counted(program: counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    asked = [(way, evidence, demand) for way in WAYS for evidence in "as" for demand in ("qr" if way == "t" else "ajqr")]
    jobs = [(case, *a) for case in CASES for a in asked]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, CASES[j[0]].text(*j[1:]), accounts[j[0]].printed(*j[1:])), jobs), strict=True))
    yield "answers and verdict together: comparisons of keys / bits of keys compared / steps to look / steps to put in"
    yield "query | evidence | " + " | ".join(WAYS[way] for way in "cpgib")
    for case, account in accounts.items():
        hinted = bool(account.met["a"])
        for evidence in "as":
            of = {way: done[case, way, evidence, "q"] for way in WAYS}
            for way in "pgibt":
                for demand in "qr" if way == "t" else "ajqr":
                    w, times = done[case, way, evidence, demand], 2 if way == "t" else 1
                    if (w["made"], w["landed"], w["walked"]) != ((times, 0, times * of["c"]["pruned"]) if hinted else (0, 0, 0)):
                        fail(f"{case}, {way}{evidence}{demand}: {w}; CA20F {of['c']}")
                    if w["ordinary"] != done[case, "p", evidence, "a"]["ordinary"]:
                        fail(f"{case}, {way}{evidence}{demand}: the ordinary search is made again: {w}")
            lists = [gathered.gathering(list(account.met["s"]))] + [gathered.gathering(list(account.met["a"]))] * (evidence == "a" and tested(account))
            along = sum(x.compared for x in lists)       # what the two gatherings compare
            if (of["p"]["compared"] - of["g"]["compared"], of["i"]["compared"], of["b"]["compared"], of["b"]["bits"] - of["g"]["bits"]) != (along, along, 0, of["i"]["bits"] - of["p"]["bits"]):
                fail(f"{case}, {EVIDENCE[evidence]}: {of}; expected {along} comparisons in the gathering")
            if (of["g"]["found"], of["g"]["inserted"], of["p"]["found"]) != (sum(x.found for x in lists), sum(x.inserted for x in lists), 0):
                fail(f"{case}, {EVIDENCE[evidence]}: {of['g']}; expected {lists}")
            yield f"{case} | {EVIDENCE[evidence]} | " + " | ".join(" / ".join(str(of[way][what]) for what in ("compared", "bits", "found", "inserted")) for way in "cpgib")
    yield "calls of the pruned search and of the ordinary one, for the answers, the verdict, both, both the other way round, by the sum's keys: CA20F | with both indexes | two reports, both only"
    for case in CASES:
        yield f"{case} | " + " | ".join(", ".join(f"{done[case, way, 's', d]['pruned' if way == 'c' else 'walked']} {done[case, way, 's', d]['ordinary']}" for d in demands) for way, demands in (("c", "ajqr"), ("b", "ajqr"), ("t", "qr")))


def tested(account: Seen) -> bool:
    """Whether the verdict looks at the counted keys at all."""
    return account.skips > 0 and account.verdicts["a"] != "cut"


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way, evidence, demand) for case in CASES for evidence, demand, ways in (("s", "q", "cpgibt"), ("a", "q", "cb"), ("s", "a", "cb")) for way in ways]


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "evidence", "demand", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for case, way, evidence, demand in TIMED if turn % 2 else reversed(TIMED):
                last = turn == samples + 1
                sample = timing.run(program, CASES[case].text(way, evidence, demand), ("-G1", "-A64k", "-F0.01") if last else ())
                if sample is None or sample.output != accounts[case].printed(way, evidence, demand) + "\n":
                    fail(f"{case}, {way}{evidence}{demand}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, case, way, evidence, demand, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")),
                                    f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, ...], list[dict[str, str]]] = {}
    live: dict[tuple[str, ...], float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["way"], row["evidence"], row["demand"])
            if row["round"] == "live":
                live[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)
    print("ms: median (range); allocated MB; live MB\nquery | evidence | asked | " + " | ".join(WAYS.values()))
    for case in CASES:
        for evidence, demand, what in (("s", "q", "both"), ("a", "q", "both"), ("s", "a", "answers")):
            cells = []
            for place in ((case, way, evidence, demand) for way in WAYS):
                if place in timed:
                    times = [1000 * float(row["elapsed s"]) for row in timed[place]]
                    cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {live[place]:.2f}")
                else:
                    cells.append("-")
            print(f"{case} | {EVIDENCE[evidence]} | {what} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca22o"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca22o", capture_output=True, text=True)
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
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca22o" / ".hpc")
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
