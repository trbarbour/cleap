#!/usr/bin/env python3
"""Step CA23Q: one test for all skipped work, with and without the two indexes, compiled, compared, counted and measured (doc/reports/REPORT-CA23Q.md). Run by hand;
the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23q/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23q/run.py record'                the same, but write agda/ca23q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23q/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca23q/run.py table <raw.csv>                                            the summary, from the raw samples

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
RECORDED: Final = HERE / "ca23q" / "recorded.txt"
MALFORMED: Final = ("wbsq 1 1 1 1 1", "wbsq 1 1 1 1 1 1 1", "xbsq 1 1 1 1 1 1", "wxsq 1 1 1 1 1 1", "wesq 1 1 1 1 1 1", "wbxq 1 1 1 1 1 1", "wbsx 1 1 1 1 1 1", "wtso 1 1 1 1 1 1", "wbs")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23q: {message}")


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
WAYS: Final = {"c": "CA20F", "p": "a test for each subtree, no index", "o": "one test, no index", "i": "a test for each subtree, both indexes", "b": "one test, both indexes",
               "e": "the same, verdict alone", "t": "the test always made", "s": "two searches"}


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    verdicts: dict[str, str]                             # by evidence, from a test of each skipped subtree
    skips: int
    keys: dict[str, int]                                 # how many are counted
    met: dict[str, tuple[Key, ...]]                      # the keys met on the way, by the list that is gathered
    tests: dict[str, tuple[int, ...]]                    # the steps of each test, where every skipped subtree has one, up to the first that fails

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
    tests = {sum(k not in dict(s.state) for k in counted) <= s.fuel for s in report.skips}
    if tests != {len(counted) <= fuel}:
        fail("the skipped subtrees don't agree with the one test")
    return "exhausted" if tests == {True} else "unknown: too little fuel"


def tests_of(report: pruning.Report, counted: tuple[Key, ...] | None) -> tuple[int, ...]:
    if report.cut or counted is None:
        return ()
    steps = []
    for s in report.skips:
        open_ = sum(k not in dict(s.state) for k in counted)
        steps.append(min(open_, s.fuel) + 1)
        if open_ > s.fuel:
            break
    return tuple(steps)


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
    return Seen(tuple(found), status, dict.fromkeys(EVIDENCE, status), 0, dict.fromkeys(EVIDENCE, 0), {"a": (), "s": ()}, dict.fromkeys(EVIDENCE, ()))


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
    return Seen(tuple(whole.found), status, said, len(short.skips), {"n": 0, "a": len(keys["a"]), "s": len(keys["s"])}, met, {evidence: tests_of(short, keys.get(evidence)) for evidence in EVIDENCE})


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
ASKED: Final = [(way, evidence, demand) for way, demands in (("c", "qo"), ("p", "qo"), ("o", "ajqro"), ("i", "qo"), ("b", "ajqro"), ("e", "j"), ("t", "q"), ("s", "q")) for evidence in EVIDENCE for demand in demands]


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
    "different keys": Query("w", 40, 20, 40, 20, ENOUGH, 60), "fuel for all": Query("w", 40, 20, 40, 20, ENOUGH, 80), "low fuel": Query("w", 40, 20, 40, 20, ENOUGH, 30),
    "one unit short": Query("w", 40, 20, 40, 20, ENOUGH, 59), "many unused": Query("w", 40, 200, 40, 20, ENOUGH, 60), "refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60),
    "nothing skipped": Query("w", 0, 200, 0, 0, ENOUGH, 60), "no budget": Query("w", 40, 20, 40, 20, 0, 60),
    "carried": Query("c", 40, 20, 40, 20, ENOUGH, 80), "carried, cut": Query("c", 40, 20, 40, 20, ENOUGH, 60), "repeated keys": Query("d", 83, 0, 40, 0, ENOUGH, 40),
    "small": Query("w", 4, 2, 4, 2, ENOUGH, 6), "no package": Query("f", 30, 0, 30, 15, ENOUGH, 45)}
COUNTED: Final = {"landed": ("CA20F.Use", "report'45'with"), "made": ("CA22O.Use", "made'45'with"), "pruned": ("CA15E.Prune", "prune"), "walked": ("CA22O.Search", "walk"),
                  "ordinary": ("Kics.Runtime", "search"), "compared": ("CA18B.Hints", "among"), "bits": ("Kics.Runtime", "sameID"),
                  "opened": ("CA15E.Prune", "opens"), "tested": ("CA15E.Prune", "at'45'most"), "decided": ("Kics.Runtime", "decided"),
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
    asked = [(way, evidence, demand) for way, demands in (("c", "ajq"), ("p", "ajq"), ("o", "ajqr"), ("i", "ajq"), ("b", "ajqr"), ("e", "j"), ("t", "q"), ("s", "q")) for evidence in EVIDENCE for demand in demands]
    jobs = [(case, *a) for case in CASES for a in asked]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, CASES[j[0]].text(*j[1:]), accounts[j[0]].printed(*j[1:])), jobs), strict=True))

    def of(case: str, way: str, evidence: str, demand: str) -> Work:
        """Without the solver's own use of `at-most`, which the answers alone have too."""
        w = done[case, way, evidence, demand]
        landed = {"c": "c", "p": "p", "o": "o", "i": "i"}.get(way, "b")
        searches = 2 if way == "s" else 1 if w["walked"] or w["landed"] else 0
        return w | {"tested": w["tested"] - searches * done[case, landed, evidence, "a"]["tested"]}

    def show(w: Work) -> str:
        return " / ".join(str(w[what]) for what in ("walked", "opened", "tested", "decided", "compared", "bits"))

    yield "calls of the search / steps along the counted keys for a subtree's price / steps of the tests / decisions looked at / comparisons of keys / bits of keys compared"
    yield "query | evidence | skipped subtrees, counted keys | asked | " + " | ".join(WAYS[way] for way in "poib")
    for case, account in accounts.items():
        q, hinted = CASES[case], bool(account.met["a"]) or CASES[case].name != "f"
        for evidence in EVIDENCE:
            keys = account.keys[evidence]
            asks = account.skips > 0 and evidence != "n" and account.verdicts["a"] != "cut"         # whether the verdict needs a test at all
            along = min(keys, q.fuel) + 1                # the steps of one test
            if len({done[case, way, "n", "a"]["tested"] for way in "poib"} | {done[case, way, evidence, "a"]["tested"] for way in "poib"}) != 1:
                fail(f"{case}, {evidence}: a test for the answers")
            for way in "ob":
                if (new := of(case, way, evidence, "q"))["opened"] != 0 or new["tested"] != (along if asks else 0):
                    fail(f"{case}, {way}{evidence}: {new}; expected {'one test' if asks else 'no test'} of {keys} keys")
                for demand in "ajqr":
                    w = of(case, way, evidence, demand)
                    if (w["made"], w["landed"], w["walked"], w["ordinary"]) != (int(hinted), 0, of(case, "p", evidence, "a")["walked"], of(case, "p", evidence, "a")["ordinary"]):
                        fail(f"{case}, {way}{evidence}{demand}: more than one search: {w}")
            if hinted and of(case, "s", evidence, "q")["walked"] != 2 * of(case, "b", evidence, "q")["walked"]:
                fail(f"{case}: two searches aren't told from one")
            always = along if hinted and evidence != "n" and account.verdicts["a"] != "cut" else 0
            covered = hinted and evidence == "a" and keys <= q.fuel
            # Alone: the test comes first, and is made once, also if it fails.
            first = along if hinted and evidence == "a" else of(case, "b", evidence, "j")["tested"]
            if (e := of(case, "e", evidence, "j"))["walked"] != (0 if covered else of(case, "b", evidence, "j")["walked"]) or e["tested"] != first:
                fail(f"{case}, {evidence}: {e}; expected {first} steps of the test, {'no' if covered else 'one'} search")
            each = account.tests[evidence]
            for way in "pi":
                old = of(case, way, evidence, "q")
                if (old["opened"], old["tested"]) != (len(each) * (keys + 1), sum(each)):
                    fail(f"{case}, {way}{evidence}: {old}; expected {len(each)} tests, {sum(each)} steps")
            if of(case, "t", evidence, "q")["tested"] != always:
                fail(f"{case}, {evidence}: {of(case, 't', evidence, 'q')}; expected {always}")
            # One test and the indexes save separately.
            if any(of(case, "p", evidence, "q")[what] - of(case, "o", evidence, "q")[what] != of(case, "i", evidence, "q")[what] - of(case, "b", evidence, "q")[what] for what in ("opened", "tested", "decided")):
                fail(f"{case}, {evidence}: the savings don't add up")
            if evidence != "n":
                yield f"{case} | {EVIDENCE[evidence]} | {account.skips}, {keys} | both | " + " | ".join(show(of(case, way, evidence, "q")) for way in "poib")
                yield f"{case} | {EVIDENCE[evidence]} | | verdict alone | - | - | - | {show(of(case, 'e', evidence, 'j'))}"
                if always != of(case, "b", evidence, "q")["tested"]:
                    yield f"{case} | {EVIDENCE[evidence]} | | both, the test always made | - | - | - | {show(of(case, 't', evidence, 'q'))}"


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way, evidence, demand) for case in CASES for evidence in "sa" for demand, ways in (("q", "cpoib"), ("j", "be"), ("a", "b" if evidence == "s" else "")) for way in ways]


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
    print("ms: median (range); allocated MB; live MB\nquery | evidence | asked | " + " | ".join(WAYS[way] for way in "cpoibe"))
    for case in CASES:
        for evidence, demand, what in ((e, d, w) for e in "sa" for d, w in (("q", "both"), ("j", "verdict"), ("a", "answers")) if (e, d) != ("a", "a")):
            cells = []
            for place in ((case, way, evidence, demand) for way in "cpoibe"):
                if place in timed:
                    times = [1000 * float(row["elapsed s"]) for row in timed[place]]
                    cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {live[place]:.2f}")
                else:
                    cells.append("-")
            print(f"{case} | {EVIDENCE[evidence]} | {what} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca23q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca23q", capture_output=True, text=True)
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
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca23q" / ".hpc")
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
