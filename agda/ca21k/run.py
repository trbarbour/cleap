#!/usr/bin/env python3
"""Step CA21K: CA19F's quick report made once, compiled, compared, counted and measured (doc/reports/REPORT-CA21K.md). Run by
hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21k/run.py check'                 outputs and counts, against the records
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21k/run.py record'                the same, but write the records
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21k/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca21k/run.py table <raw.csv>                                            the summary, from the raw samples

Everything runs on copies, in three versions: CA15E as it was before step CA20H (`before`), with that step's repair (`after`),
and with the repair and the proposed change of CA19F too (`proposed`). The versions are made from whichever text the tree has,
so this gives the same on a tree from before CA20H and on one from after it. How often a function was entered is GHC's own
count (`-fhpc`), as in step CA19H. The times are of a build without it. `recorded.txt` must be met. `observed.txt` has the counts of
today's CA19F and of the inner search. They are written down and not demanded, so a later repair doesn't break this check.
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
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca21k" / "recorded.txt"
OBSERVED: Final = HERE / "ca21k" / "observed.txt"
MALFORMED: Final = ("cob 1 1 1 1 1", "cob 1 1 1 1 1 1 1", "xob 1 1 1 1 1 1", "cxb 1 1 1 1 1 1", "cox 1 1 1 1 1 1", "co")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21k: {message}")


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
Pair = tuple[int, int]


# ---------------------------------------------------------------------------------------------------------------------
# The queries and what they must print

@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, way: str, demand: str) -> str:
        return f"{self.name}{way}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"


@dataclass(frozen=True)
class Seen:
    found: tuple[Pair, ...]
    status: str                                          # the reference's
    told: str                                            # what is said without a second search
    once: int                                            # nodes and hints of one pruned search, or 0 on the ordinary route

    def printed(self, demand: str, settled: bool) -> str:
        said, listed = self.status if settled else self.told, "".join(f" ({x},{y})" for x, y in self.found)
        match demand:
            case "a":
                return listed
            case "s":
                return said
            case "b":
                return f"{listed} {said}"
            case "r":
                return said + listed
            case "v":
                return f"{len(self.found)} {sum(x + y for x, y in self.found)} {said}"
        fail(f"no demand {demand}")


def below(supply: pruning.Key, x: pruning.Number) -> pruning.Number:
    """`upTo x`, where `x` is itself drawn: the choices of `x` come first."""
    match x:
        case pruning.Numeral(value):
            return pruning.up_to(supply, value)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, below(supply, off), below(supply, on))
    fail("not a number of `upTo`")


def plus(x: pruning.Number, y: pruning.Number) -> pruning.Number:
    match x:
        case pruning.Numeral(value):
            return pruning.More(value, y)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, plus(off, y), plus(on, y))
    fail("not a number of `upTo`")


def guard_of(q: Query) -> pruning.Guard:
    draw, Var, Plus, Up = pruning.up_to, pruning.Var, pruning.Plus, pruning.Up
    x = draw((False,), q.b)
    if q.name == "b":
        y, z = below((True, False), x), draw((True, True), q.c)
        total = Plus(Plus(Var(3), Up(Plus(Var(4), Var(4)))), Plus(Var(5), Plus(Var(5), Var(5))))
        return pruning.Guard(total, q.t, (*map(pruning.Numeral, (q.b, q.t, q.c)), x, y, z), (plus(x, y), z))
    y, w = draw((True, True), q.c), draw((True, False), q.u)
    if q.name == "c":
        return pruning.Guard(Plus(Var(3), Plus(Var(4), Var(4))), q.t, (*map(pruning.Numeral, (q.t, q.b, q.c)), x, y), (x, y))
    return pruning.Guard(Plus(Var(4), Plus(Var(6), Var(6))), q.t, (*map(pruning.Numeral, (q.t, q.u, q.b, q.c)), x, w, y), (x, y))


def area(q: Query) -> Seen:
    """`y` is read in the product only if `x` isn't 0, and otherwise for the answer."""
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
    return Seen(tuple(found), status, status, 0)


def seen(q: Query) -> Seen:
    if q.name == "f":
        return area(q)
    guard = guard_of(q)
    solver = pruning.Solver(tuple(dict.fromkeys(k for a in guard.env for k in pruning.keys(a))), q.budget)
    whole, short = pruning.go(guard, q.fuel, None), pruning.go(guard, q.fuel, solver)
    told = pruning.told(solver, short)
    if whole.found != short.found or told not in (None, whole.cut):
        fail(f"{q}: the account disagrees with itself")
    return Seen(tuple(whole.found), pruning.status(whole.cut), "not-known" if told is None else pruning.status(told), short.visits + short.hints)


def grid() -> Iterator[Query]:
    for budget in (0, 1, ENOUGH):
        for b in range(4):
            for c in range(3):
                for fuel in range(b + c + 2):
                    for t in range(b + 2 * c + 2):
                        yield Query("c", t, 0, b, c, budget, fuel)
                    for t in range(b * c + 2):
                        yield Query("f", t, 0, b, c, budget, fuel)
        for u in range(3):
            for t in range(8):
                for fuel in range(6 + u):
                    yield Query("w", t, u, 2, 2, budget, fuel)
        for b in range(3):
            for t in range(3 * b + 5):
                for fuel in range(2 * b + 3):
                    yield Query("b", t, 0, b, 1, budget, fuel)


# ---------------------------------------------------------------------------------------------------------------------
# The three versions

HELPER: Final = """private
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

"""
VISIT: Final = "= visit (pruneC"
ONCE: Final = "= once visit (pruneC"
QUICK: Final = ("  quick (hints-for n P) T = found (report-at n P) , status-known (size (keys-of P)) (key (keys-of P)) k (report-at n P)\n"
                "  quick plain        T = let o = search m [] T in answers o , it-is (status o)\n")
PROPOSED: Final = ("  quick (hints-for n P) T = from-report (size (keys-of P)) (key (keys-of P)) (report-at n P)\n"
                   "    where\n"
                   "    from-report : (u : Nat) (key : Unknown u → ID) → Report u (Nat × Nat) → List (Nat × Nat) × Told\n"
                   "    from-report u key (report xs w us _ _) = xs , tells w (all-ample u key k us)\n"
                   "  quick plain        T = once from-outcome (search m [] T)\n"
                   "    where\n"
                   "    from-outcome : Outcome (Nat × Nat) → List (Nat × Nat) × Told\n"
                   "    from-outcome (outcome xs s) = xs , it-is s\n"
                   "    once : (Outcome (Nat × Nat) → List (Nat × Nat) × Told) → Outcome (Nat × Nat) → List (Nat × Nat) × Told\n"
                   "    once f o = f o\n")
IMPORT: Final = "open import CA15E.Prune\n"
VERSIONS: Final = ("before", "after", "proposed")


def changed(file: Path, old: str, new: str) -> None:
    text = file.read_text()
    if text.count(old) != 1:
        fail(f"{file.name} doesn't have this exactly once: {old}")
    file.write_text(text.replace(old, new))


def build(root: Path, version: str, *flags: str) -> Path:
    for part in ("src", "clients", "ca21k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    prune, package = root / "clients" / "CA15E" / "Prune.agda", root / "clients" / "CA19F" / "Package.agda"
    repaired = ONCE in prune.read_text()
    if version == "before" and repaired:
        changed(prune, ONCE, VISIT)
    if version != "before" and not repaired:
        changed(prune, VISIT, ONCE)
        changed(prune, "visit : {n : Nat}", HELPER + "visit : {n : Nat}")
    if version == "proposed" and QUICK in package.read_text():
        changed(package, QUICK, PROPOSED)
        changed(package, IMPORT, IMPORT + "open import CA13H.Language using () renaming (Var to Unknown)\n")
    todo = [["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"]]
    if version == "proposed":                            # do CA19F's theorems and closed cases still hold?
        todo += [["agda", f"../clients/{file}.agda"] for file in ("CA19F/Right", "CA19F/Controls", "CA21K/Right", "CA21K/Controls")]
    for command in todo:
        done = subprocess.run(command, cwd=root / "ca21k", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"{version}: {command[-1]} isn't accepted: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# ---------------------------------------------------------------------------------------------------------------------

WAYS: Final = {"l": "CA19F's quick", "o": "one report", "t": "two reports", "u": "without the helper", "n": "CA19F, settled"}
DEMANDS: Final = "asbr"


def compared(programs: dict[str, counting.Program]) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(q.text(way, demand), x.printed(demand, way == "n")) for q, x in zip(queries, accounts, strict=True) for way in WAYS for demand in DEMANDS + "v"]
    for version, program in programs.items():
        tix = program.path.parent / "grid.tix"
        for (request, want), got in zip(pairs, program.ask([request for request, _ in pairs], tix), strict=True):
            if got != want:
                fail(f"{version}, {request}: the program prints {got!r}; expected {want!r}")
        if answered := [line for line in program.ask(list(MALFORMED), tix) if line != "not a request"]:
            fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests, in each of {len(programs)} versions; {len(MALFORMED)} malformed requests refused"
    for name, what in (("c", "change"), ("b", "bundle"), ("w", "wider"), ("f", "area")):
        told = [x.told for q, x in zip(queries, accounts, strict=True) if q.name == name]
        yield f"  {what}: {len(told)} queries; " + ", ".join(f"{told.count(said)} {said}" for said in ("exhausted", "cut", "not-known"))


CASES: Final = {
    "payment": Query("c", 60, 0, 60, 30, ENOUGH, 90), "payment, cut": Query("c", 60, 0, 60, 30, ENOUGH, 45),
    "refuted at the root": Query("c", 121, 0, 60, 30, ENOUGH, 90), "dependent draw": Query("b", 30, 0, 12, 12, ENOUGH, 40),
    "status not known": Query("w", 40, 10, 40, 20, ENOUGH, 60), "ordinary route": Query("f", 30, 0, 30, 15, ENOUGH, 45),
    "ordinary route, cut": Query("f", 30, 0, 30, 15, ENOUGH, 20)}


@dataclass(frozen=True)
class Work:
    reports: int
    pruned: int
    searched: int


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
    return Work(*(entered(program, text, *place) for place in (("CA19F.Package", "report'45'at"), ("CA15E.Prune", "prune"), ("Kics.Runtime", "search"))))


def counted(programs: dict[str, counting.Program]) -> tuple[list[str], list[str]]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(version, case, way, demand) for version in programs for case in CASES for way in WAYS for demand in DEMANDS]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(programs[j[0]], CASES[j[1]].text(j[2], j[3]), accounts[j[1]].printed(j[3], j[2] == "n")), jobs), strict=True))
    must = ["reports made, or on the ordinary route the calls of the search: answers, status, answers then status, status then answers",
            "case | " + " | ".join(WAYS[way] for way in "ot")]
    for case, account in accounts.items():
        cells = []
        for way in "ot":
            for version in programs:
                a, s, b, r = (done[version, case, way, demand] for demand in DEMANDS)
                if account.once:
                    want = [1, 1, 1, 1] if way == "o" else [1, 1, 2, 2]
                    if (got := [x.reports for x in (a, s, b, r)]) != want:
                        fail(f"{version}, {case}, {WAYS[way]}: {got} reports; expected {want}")
                    if way == "o" and version != "before" and not a.pruned == b.pruned == r.pruned == account.once:
                        fail(f"{version}, {case}: {a.pruned}, {b.pruned}, {r.pruned} calls of the pruned search; expected {account.once}")
                    if any(x.searched for x in (a, s, b, r)):
                        fail(f"{version}, {case}: the reference is searched")
                else:
                    if any(x.reports or x.pruned for x in (a, s, b, r)):
                        fail(f"{version}, {case}: a report is made on the ordinary route")
                    if not b.searched == r.searched == (a.searched if way == "o" else a.searched + s.searched):
                        fail(f"{version}, {case}, {WAYS[way]}: {a.searched}, {s.searched}, {b.searched}, {r.searched} calls of the search")
            cells.append(" ".join(str(x.reports if account.once else x.searched) for x in (a, s, b, r)))
        must.append(f"{case} | " + " | ".join(cells))
    seen_too = ["calls of the pruned search, or on the ordinary route of the search: answers, status, both", "version | case | " + " | ".join(WAYS.values())]
    for version in programs:
        for case, account in accounts.items():
            seen_too.append(f"{version} | {case} | " + " | ".join(
                " ".join(str(x.pruned if account.once else x.searched) for x in (done[version, case, way, demand] for demand in "asb")) for way in WAYS))
    seen_too.append("reports by CA19F's quick, for the dependent draw: answers, status, both, both the other way round")
    seen_too += [f"{version} | " + " ".join(str(done[version, "dependent draw", "l", demand].reports) for demand in DEMANDS) for version in programs]
    return must, seen_too


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(version, case, way, demand) for case in CASES for demand in "asv" for version in ("before", "after") for way in "lo"]


def measure(programs: dict[str, Path], samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "version", "case", "way", "demand", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for version, case, way, demand in TIMED if turn % 2 else reversed(TIMED):
                last = turn == samples + 1
                sample = timing.run(programs[version], CASES[case].text(way, demand), ("-G1", "-A64k", "-F0.01") if last else ())
                if sample is None or sample.output != accounts[case].printed(demand, False) + "\n":
                    fail(f"{version}, {case}, {way}{demand}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, version, case, way, demand, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")),
                                    f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[tuple[str, ...], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault((row["version"], row["case"], row["way"], row["demand"], "live" if row["round"] == "live" else "timed"), []).append(row)
    print("ms: median (range); allocated MB; live MB\ncase, demand | " + " | ".join(f"{version}, {WAYS[way]}" for version in ("before", "after") for way in "lo"))
    for case in CASES:
        for demand, what in (("a", "answers"), ("s", "status"), ("v", "both")):
            cells = []
            for version in ("before", "after"):
                for way in "lo":
                    rows, live = groups[version, case, way, demand, "timed"], groups[version, case, way, demand, "live"]
                    times = [1000 * float(row["elapsed s"]) for row in rows]
                    cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}; {float(live[0]['live MB']):.2f}")
            print(f"{case}, {what} | " + " | ".join(cells))


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure({version: build(Path(name) / version, version, "-rtsopts") for version in ("before", "after")}, int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                with ThreadPoolExecutor(2) as pool:     # each needs about 3 GB
                    paths = dict(zip(VERSIONS, pool.map(lambda version: build(Path(name) / version, version, "-fhpc"), VERSIONS), strict=True))
                programs = {version: counting.Program(path, Path(name) / version / "ca21k" / ".hpc") for version, path in paths.items()}
                must, seen_too = counted(programs)
                recorded, observed = "\n".join([*compared(programs), *must]) + "\n", "\n".join(seen_too) + "\n"
            print(recorded + observed, end="")
            if command == "record":
                RECORDED.write_text(recorded)
                OBSERVED.write_text(observed)
            elif recorded != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
            elif observed != OBSERVED.read_text():
                print(f"not what {OBSERVED.name} says; that is no failure")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
