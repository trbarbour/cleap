#!/usr/bin/env python3
"""Step CA22L: one test for all skipped work, compiled, compared, counted and measured (doc/reports/REPORT-CA22L.md). Run by hand;
the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22l/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22l/run.py record'                the same, but write agda/ca22l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22l/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca22l/run.py table <raw.csv>                                            the summary, from the raw samples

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
RECORDED: Final = HERE / "ca22l" / "recorded.txt"
MALFORMED: Final = ("wosq 1 1 1 1 1", "wosq 1 1 1 1 1 1 1", "xosq 1 1 1 1 1 1", "wxsq 1 1 1 1 1 1", "woxq 1 1 1 1 1 1", "wosx 1 1 1 1 1 1", "wesq 1 1 1 1 1 1", "wos")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22l: {message}")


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
    x = draw((False,), q.b)
    if q.name == "d":
        y = weighed(x, x)
        return pruning.Guard(Plus(Var(3), Var(2)), q.t, (*map(pruning.Numeral, (q.b, q.t)), x, y), (x, y))
    w, y = draw((True, False), q.u), draw((True, True), q.c)
    env = (*map(pruning.Numeral, (q.t, q.u, q.b, q.c)), x, w, y)
    return pruning.Guard(Plus(Var(4), Plus(Var(6), Var(6))), q.t, env, (x, y if q.name == "w" else w))


def once(met: Iterator[Key]) -> tuple[Key, ...]:
    return tuple(dict.fromkeys(met))


def sum_keys(guard: pruning.Guard) -> tuple[Key, ...]:
    return once(k for i in pruning.items(guard.total) if i is not None for k in pruning.keys(guard.env[i]))


def draw_keys(guard: pruning.Guard) -> tuple[Key, ...]:
    return once(k for a in guard.env for k in pruning.keys(a))


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed

EVIDENCE: Final = {"n": "no evidence", "a": "all draws", "s": "the sum's keys"}
WAYS: Final = {"c": "CA20F", "o": "one test", "e": "one test, verdict early", "t": "one test, two reports"}


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    verdicts: dict[str, str]                             # by evidence, from a test of each skipped subtree
    alone: str                                           # the wrong rule
    skips: int
    keys: dict[str, int]                                 # how many are counted
    nodes: int

    def printed(self, way: str, evidence: str, demand: str) -> str:
        said, listed = self.alone if way == "z" else self.verdicts[evidence], "".join(f" ({x},{y})" for x, y in self.found)
        return {"a": listed, "j": said, "q": f"{listed} {said}", "r": said + listed, "o": self.status + listed}[demand]


def verdict(report: pruning.Report, counted: tuple[Key, ...] | None, fuel: int) -> str:
    """A test for each skipped subtree, as CA20F has it. That one test does is what the Agda proves."""
    if report.cut:
        return "cut"
    if not report.skips:
        return "exhausted"
    if counted is None:
        return "unknown: no evidence"
    tests = {sum(k not in dict(s.state) for k in counted) <= s.fuel for s in report.skips}
    if tests != {len(counted) <= fuel}:
        fail("the skipped subtrees don't agree with the one test")
    return "exhausted" if tests == {True} else "unknown: too little fuel"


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
    return Seen(tuple(found), status, dict.fromkeys(EVIDENCE, status), status, 0, dict.fromkeys(EVIDENCE, 0), 0)


def seen(q: Query) -> Seen:
    if q.name == "f":
        return area(q)
    guard = guard_of(q)
    keys = {"a": draw_keys(guard), "s": sum_keys(guard)}
    whole, short = pruning.go(guard, q.fuel, None), pruning.go(guard, q.fuel, pruning.Solver(keys["s"], q.budget))
    said = {evidence: verdict(short, keys.get(evidence), q.fuel) for evidence in EVIDENCE}
    status = pruning.status(whole.cut)
    if whole.found != short.found or any(not v.startswith("unknown") and v != status for v in said.values()):
        fail(f"{q}: the account disagrees with itself")
    alone = "exhausted" if len(keys["s"]) <= q.fuel else "unknown: too little fuel"
    return Seen(tuple(whole.found), status, said, alone, len(short.skips), {"n": 0, "a": len(keys["a"]), "s": len(keys["s"])}, short.visits + short.hints)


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
ASKED: Final = [(way, evidence, demand) for way, demands in (("c", "ajqro"), ("o", "ajqro"), ("e", "j"), ("t", "qr")) for evidence in EVIDENCE for demand in demands] + [("z", "s", "j")]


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
    yield "query | asked | with skipped subtrees | verdicts by all draws: exhausted, cut, unknown | by the sum's keys | false: the sum alone"
    for name in "wcdf":
        some = [x for q, x in zip(queries, accounts, strict=True) if q.name == name]
        wrong = sum(not x.alone.startswith("unknown") and x.alone != x.status for x in some)
        if (wrong == 0) == (name == "c"):
            fail(f"{name}: the wrong rule fails {wrong} times")
        cells = []
        for evidence in "as":
            said = Counter(x.verdicts[evidence].split(":")[0] for x in some)
            cells.append(", ".join(str(said[v]) for v in ("exhausted", "cut", "unknown")))
        yield " | ".join(map(str, (name, len(some), sum(x.skips > 0 for x in some), *cells, wrong)))


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "wider": Query("w", 40, 20, 40, 20, ENOUGH, 60), "wider, fuel for all": Query("w", 40, 20, 40, 20, ENOUGH, 80), "wider, too little fuel": Query("w", 40, 20, 40, 20, ENOUGH, 59),
    "wider, refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60), "wider, many unused": Query("w", 40, 200, 40, 20, ENOUGH, 60),
    "carried": Query("c", 40, 20, 40, 20, ENOUGH, 80), "carried, cut": Query("c", 40, 20, 40, 20, ENOUGH, 60),
    "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40), "no package": Query("f", 30, 0, 30, 15, ENOUGH, 45)}
COUNTED: Final = {"reports": ("CA20F.Use", "report'45'with"), "pruned": ("CA15E.Prune", "prune"), "listed": ("CA15E.Prune", "opens"),
                  "decided": ("Kics.Runtime", "decided"), "bits": ("Kics.Runtime", "sameID")}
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
    asked = [(way, evidence, demand) for way, demands in (("c", "ajqr"), ("o", "ajqr"), ("e", "j"), ("t", "qr")) for evidence in "as" for demand in demands]
    jobs = [(case, *a) for case in CASES for a in asked]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, CASES[j[0]].text(*j[1:]), accounts[j[0]].printed(*j[1:])), jobs), strict=True))
    yield "for the verdict: skipped subtrees, keys counted; steps along lists of keys to price them, CA20F and one test; decisions looked at; bits of keys compared; reports by CA20F, one test, early"
    yield "query | evidence | skipped | keys | priced | decisions | bits | reports"
    for case, account in accounts.items():
        for evidence in "as":
            old, new, early = (done[case, way, evidence, "j"] for way in "coe")
            tested = account.skips if account.verdicts[evidence] == "exhausted" else min(account.skips, 1) if account.verdicts[evidence] != "cut" else 0
            if (old["listed"], new["listed"]) != (tested * (account.keys[evidence] + 1), 0):
                fail(f"{case}, {EVIDENCE[evidence]}: {old}, {new}; expected {tested} tests of {account.keys[evidence]} keys")
            known = CASES[case].fuel >= account.keys["a"] and evidence == "a" and account.keys["a"] > 0
            made = 1 if account.keys["a"] else 0
            if (new["reports"], early["reports"], early["pruned"] == 0) != (made, made - known, known or not made):
                fail(f"{case}, {EVIDENCE[evidence]}: {new}, {early}")
            for demand in "qr":
                if (one := done[case, "o", evidence, demand]["reports"], two := done[case, "t", evidence, demand]["reports"]) != (made, 2 * made):
                    fail(f"{case}, {EVIDENCE[evidence]}: {one} reports, and {two} by the control")
                if done[case, "o", evidence, demand]["pruned"] != done[case, "o", evidence, "a"]["pruned"]:
                    fail(f"{case}: more than one search for both parts")
            yield f"{case} | {EVIDENCE[evidence]} | {account.skips} | {account.keys[evidence]} | {old['listed']}, {new['listed']} | {old['decided']}, {new['decided']} | {old['bits']}, {new['bits']} | {old['reports']}, {new['reports']}, {early['reports']}"
    yield "calls of the pruned search for the answers, the verdict, both, both the other way round, by the sum's keys: " + ", ".join(WAYS[way] for way in "co")
    for case in CASES:
        yield f"{case} | " + " | ".join(" ".join(str(done[case, way, "s", demand]["pruned"]) for demand in "ajqr") for way in "co")


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way, evidence, demand) for case in CASES if case != "wider, too little fuel" for evidence in "as" for demand, ways in (("j", "coe"), ("q", "co")) for way in ways]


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
    print("ms: median (range); allocated MB; live MB\nquery | evidence | asked | " + " | ".join(WAYS[way] for way in "coe"))
    for case in CASES:
        for evidence in "as":
            for demand, what in (("j", "verdict"), ("q", "both")):
                cells = []
                for place in ((case, way, evidence, demand) for way in "coe"):
                    if place in timed:
                        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
                        cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {live[place]:.2f}")
                if cells:
                    print(f"{case} | {EVIDENCE[evidence]} | {what} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca22l"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca22l", capture_output=True, text=True)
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
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca22l" / ".hpc")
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
