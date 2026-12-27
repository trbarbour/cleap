#!/usr/bin/env python3
"""Step CA28O: one search and a certificate, against settling with a second search, a solver budget of zero and the ordinary search.
Compiled, compared with an account in Python, counted and measured (doc/reports/REPORT-CA28O.md). Run by hand; the study's check
covers agda/clients/CA28O and agda/test/refused/CA28O only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28o/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28o/run.py record'                the same, but write agda/ca28o/recorded/check.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28o/run.py fault'                 wrong programs; the comparison must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28o/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28o/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca28o/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a search is step CA18B's, and the queries are those of steps CA23Q and CA27B. The ordinary search is walked with the
decisions as they are, and the pruned one on numbers with the decisions taken, so the two accounts check each other. Whether a path is
a certificate is found here by following it. How often a function was entered is GHC's own count (`-fhpc`), and the times are of a
build without it. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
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
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28o" / "recorded" / "check.txt"
MALFORMED: Final = ("c", "ca", "ca 1 0 1 1 1", "ca 1 0 1 1 1 1 1", "xa 1 0 1 1 1 1", "cx 1 0 1 1 1 1", "ca3 1 0 1 1 1 1", "ca000 1 0 1 1 1 1", "bc 1 0 1 1 1 1", "dc1 1 0 1 0 1 1", "ca 1 0 x 1 1 1")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28o: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
wide: Final = landed("ca23q")                            # queries, GHC's counters and the clock
dependent: Final = landed("ca27b")                       # queries, and the lists of keys
pruning: Final = wide.pruning                            # step CA18B's account of the pruned search
dependent.pruning = pruning                              # each has loaded its own copy, and the classes must be the same


# ---------------------------------------------------------------------------------------------------------------------
# The account

WAYS: Final = {"c": "certified chain", "a": "path tried, always on", "s": "path tried, off at the first key", "e": "evidence alone", "z": "settled", "l": "CA19F, settled", "o": "ordinary"}


@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int
    preset: str = ""                                     # a digit for each key of the draws: open, first side, second side

    def text(self, way: str, budget: int, fuel: int) -> str:
        return f"{self.name}{way}{self.preset} {self.t} {self.u} {self.b} {self.c} {budget} {fuel}"


def bare_guard(q: Query) -> pruning.Guard:
    match q.name:
        case "c":
            return dependent.guard_of(dependent.Query("c", (q.t, q.b, q.c)))
        case "w" | "d":
            return wide.guard_of(wide.Query(q.name, q.t, q.u, q.b, q.c, 0, 0))
        case "b":
            return dependent.guard_of(dependent.Query("b", (q.b, q.t, q.c)))
        case "s":
            return dependent.guard_of(dependent.Query("s", (q.t, q.u, q.b)))
    fail(f"no query {q}")


def decided_of(q: Query, guard: pruning.Guard) -> dict[Key, bool]:
    draws, _ = dependent.lists(guard)
    return {k: digit == "2" for k, digit in zip(draws, q.preset) if digit != "0"}


def taken(a: pruning.Number, decided: dict[Key, bool]) -> pruning.Number:
    match a:
        case pruning.Choice(k, off, on) if k in decided:
            return taken(on if decided[k] else off, decided)
        case pruning.Choice(k, off, on):
            return pruning.Choice(k, taken(off, decided), taken(on, decided))
        case pruning.More(by, of):
            return pruning.More(by, taken(of, decided))
    return a


@dataclass(frozen=True)
class Seen:
    """What doesn't depend on budget and fuel."""
    bare: pruning.Guard
    decided: tuple[tuple[Key, bool], ...]
    guard: pruning.Guard                                 # with the decisions taken
    draws: tuple[Key, ...]
    of_sum: tuple[Key, ...]

    def certifies(self, off: Key | None) -> bool:
        """Follows the path in every number of the sum: it must come to a value, and no other side may have a key."""
        def along(a: pruning.Number) -> bool:
            if not isinstance(a, pruning.Choice):
                return True
            way, other = (a.off, a.on) if a.key == off else (a.on, a.off)
            return not pruning.keys(other) and along(way)
        return all(along(self.guard.env[i]) for i in pruning.items(self.guard.total) if i is not None)


@cache
def seen(q: Query) -> Seen:
    bare = bare_guard(q)
    decided = decided_of(q, bare)
    guard = pruning.Guard(bare.total, bare.target, tuple(taken(a, decided) for a in bare.env), (taken(bare.pair[0], decided), taken(bare.pair[1], decided)))
    return Seen(bare, tuple(decided.items()), guard, *dependent.lists(guard))


@dataclass(frozen=True)
class Account:
    status: str
    found: str
    visits: int
    looked: int
    second: int                                          # nodes of a second search, where the evidence doesn't know


@cache
def reference(q: Query, fuel: int) -> Account:
    s = seen(q)
    report = pruning.go(s.bare, fuel, None, s.decided)
    return Account("c" if report.cut else "e", "".join(f" ({x},{y})" for x, y in report.found), report.visits, 0, 0)


@cache
def pruned(q: Query, budget: int, fuel: int, all_draws: bool = False) -> Account:
    s, truth = seen(q), reference(q, fuel)
    counted = s.draws if all_draws else s.of_sum
    report = pruning.go(s.guard, fuel, pruning.Solver(counted, budget))
    known = "c" if report.cut else "e" if all(sum(k not in dict(skip.state) for k in counted) <= skip.fuel for skip in report.skips) else "u"
    if "".join(f" ({x},{y})" for x, y in report.found) != truth.found or known not in ("u", truth.status):
        fail(f"{q}, {budget}, {fuel}: the account disagrees with itself")
    # What was skipped is what the ordinary search visits besides.
    return Account(known, truth.found, report.visits, report.looked, 0 if known == "u" and not report.skips else pruning.go(s.guard, fuel, None).visits - report.visits)


OFF: Final[dict[str, Key | None]] = {"c": None, "a": None, "s": (False, False)}


def printed(q: Query, way: str, budget: int, fuel: int) -> str:
    truth = reference(q, fuel)
    status = truth.status
    if way in "case" and (status := pruned(q, budget, fuel).status) == "u" and way != "e" and seen(q).certifies(OFF[way]):
        status = "c"
        if truth.status != "c":
            fail(f"{q}, {fuel}: a certificate, and the search ends")
    return status + truth.found


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def queries() -> Iterator[Query]:
    for b, c in product(range(5), range(4)):
        yield from (Query("c", t, 0, b, c) for t in range(b + 2 * c + 2))
    for u, b, c in product(range(1, 3), range(4), range(3)):
        yield from (Query("w", t, u, b, c) for t in range(b + 2 * c + 2))
    yield from (Query("b", t, 0, b, c) for b, c, t in product(range(4), range(2), range(9)))
    yield from (Query("d", t, 0, b, 0) for b in range(4) for t in range(4 * b + 2))
    yield from (Query("s", t, n, a, 0) for t, n, a in product(range(5), range(4), range(3)))


def preset_queries() -> Iterator[Query]:
    """Every choice of decisions for some small queries."""
    small = [Query("c", t, 0, 2, 2) for t in range(8)] + [Query("w", t, 1, 2, 1) for t in range(6)] + [Query("b", t, 0, 2, 0) for t in range(8)] \
        + [Query("d", t, 0, 3, 0) for t in range(0, 14, 2)] + [Query("s", t, 2, 1, 0) for t in range(5)]
    for q in small:
        for digits in product("012", repeat=len(dependent.lists(bare_guard(q))[0])):
            yield Query(q.name, q.t, q.u, q.b, q.c, "".join(digits))


BUDGETS: Final = (0, 1, 2, 20)
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def grid() -> list[tuple[Query, str, int, int]]:
    return [(q, way, k, fuel) for q in (*queries(), *preset_queries()) for k in BUDGETS for fuel in range(len(seen(q).draws) + 2)
            for way in WAYS if way != "c" or q.name in "cw"]


def differing(program: wide.counting.Program, asked: list[tuple[Query, str, int, int]]) -> list[tuple[Query, str, int, int]]:
    parts = [asked[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda n: program.ask([q.text(way, k, m) for q, way, k, m in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    return [one for part, lines in zip(parts, got, strict=True) for one, line in zip(part, lines, strict=True) if line != printed(*one)]


def compared(program: wide.counting.Program) -> Iterator[str]:
    asked = grid()
    if bad := differing(program, asked):
        fail(f"{len(bad)} replies differ, the first for {bad[0][0].text(*bad[0][1:])}: expected {printed(*bad[0])!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} requests, {sum(bool(q.preset.strip('0')) for q, *_ in asked)} of them after decisions; {len(MALFORMED)} malformed requests refused"
    yield "query | choices of arguments, decisions, budget and fuel | unknown by the evidence | then told as cut, always on | off at the first key | unknown although the search ends"
    rows: dict[tuple[str, bool], Counter[str]] = {}
    for q, way, k, fuel in asked:
        if way != "e":
            continue
        row = rows.setdefault((q.name, bool(q.preset)), Counter())
        row["all"] += 1
        if pruned(q, k, fuel).status == "u":
            row["unknown"] += 1
            row["a"] += seen(q).certifies(None)
            row["s"] += seen(q).certifies(OFF["s"])
            row["ends"] += reference(q, fuel).status == "e"
    names = {"c": "change", "w": "wider", "b": "bundle, a dependent draw", "d": "weighed, a computed number", "s": "shown"}
    for (name, preset), row in rows.items():
        yield f"{names[name]}{', after decisions' if preset else ''} | " + " | ".join(str(row[c]) for c in ("all", "unknown", "a", "s", "ends"))


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "nothing pays, cut": (Query("w", 90, 20, 40, 20), 8, 40),
    "some answers, cut": (Query("w", 75, 20, 40, 20), 8, 40),
    "some answers, ends": (Query("w", 75, 20, 40, 20), 8, 80),
    "cut on the way": (Query("w", 40, 20, 40, 20), 8, 40),
    "long, nothing pays": (Query("c", 300, 0, 120, 60), 8, 120),
    "first draw decided": (Query("w", 90, 20, 40, 20, "1"), 8, 15),
    "a dependent draw": (Query("b", 200, 0, 12, 6), 8, 12)}
COLUMNS: Final = ("c", "a", "e", "z", "l", "0", "o")     # 0: the evidence alone, with a budget of nothing
COUNTED: Final = {"searches": ("CA22O.Use", "made'45'with"), "nodes": ("CA22O.Search", "walk"), "constraints": ("CA13H.Store", "tell"), "ordinary": ("Kics.Runtime", "search")}


def request(case: str, column: str) -> tuple[Query, str, int, int]:
    q, budget, fuel = CASES[case]
    return (q, "e", 0, fuel) if column == "0" else (q, column, budget, fuel)


def columns(case: str) -> Iterator[str]:
    yield from (c for c in COLUMNS if c != "c" or CASES[case][0].name in "cw")


def counted(program: wide.counting.Program) -> Iterator[str]:
    jobs = [(case, column) for case in CASES for column in columns(case)]

    def one(job: tuple[str, str]) -> dict[str, int]:
        r = request(*job)
        text = r[0].text(*r[1:])
        file = program.path.parent / f"{text.replace(' ', '-')}-{job[1]}.tix"
        if (got := program.ask([text], file)[0]) != printed(*r):
            fail(f"{text}: the program prints {got[:200]!r}; expected {printed(*r)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "searches with a solver / calls of them / constraints looked at / calls of the ordinary search"
    yield "case | reply | " + " | ".join({**WAYS, "0": "evidence alone, budget zero"}[c] for c in COLUMNS)
    for case in CASES:
        cells = []
        for column in COLUMNS:
            if (case, column) not in done:
                cells.append("")
                continue
            q, way, budget, fuel = request(case, column)
            work = done[case, column]
            if way == "o":
                want = (0, 0, 0, reference(q, fuel).visits)
            else:
                a = pruned(q, budget, fuel, way == "l")
                want = (1, a.visits, a.looked, a.second if way in "zl" and a.status == "u" else 0)
            # The compiled search is also called at a hint, which is no node of the tree. Settling stops at the first subtree that is cut.
            again = work["ordinary"] == want[3] if way == "o" else work["ordinary"] <= want[3] and (work["ordinary"] > 0) == (want[3] > 0)
            if (work["searches"], work["constraints"]) != (want[0], want[2]) or work["nodes"] < want[1] or not again:
                fail(f"{case}, {column}: counted {work}, but the account has {want}")
            cells.append(" / ".join(map(str, work.values())))
        q, budget, fuel = CASES[case]
        yield f"{case} | {reference(q, fuel).status}, {reference(q, fuel).found.count('(')} answers; the evidence says {pruned(q, budget, fuel).status} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# Wrong programs. Only the definitions are changed; no proof is part of the program.

FAULTS: Final = (
    ("an unknown status is told as exhausted", "Use", "told (unknown _) = cut", "told (unknown _) = exhausted"),
    ("a refused path is believed", "Use", "if-shown (inr _) w = unknown w", "if-shown (inr _) w = it-is cut"),
    ("a good path isn't used", "Use", "if-shown (inl _) w = it-is cut", "if-shown (inl _) w = unknown w"),
    ("the pair keeps its old numbers", "Preset", "resolve-pair (pairᴸ a b)     = pairᴸ (resolve a) (resolve b)", "resolve-pair (pairᴸ a b)     = pairᴸ a b"),
    ("a budget of the fuel's size", "Use", "one-search = quick-one k m both-indexes the-sum's", "one-search = quick-one m m both-indexes the-sum's"),
    ("one unit of fuel less", "Use", "one-search = quick-one k m both-indexes the-sum's", "one-search = quick-one k (less m) both-indexes the-sum's\n    where\n    less : Nat → Nat\n    less zero    = zero\n    less (suc m) = m"))


def faults() -> None:
    for what, file, part, instead in (("nothing is changed", "Use", "", ""), *FAULTS):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            copy(root)
            module = root / "clients" / "CA28O" / f"{file}.agda"
            text = module.read_text()
            if part and text.count(part) != 1:
                fail(f"{file} doesn't have this once: {part}")
            module.write_text(text.replace(part, instead) if part else text)
            path = compiled(root)
            if path is None:
                print(f"{what} | Agda refuses the program", flush=True)
                continue
            bad = differing(wide.counting.Program(path, root), grid())
            print(f"{what} | {len(bad)}" + (f" | {bad[0][0].text(*bad[0][1:])}" if bad else ""), flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

TIMED: Final = [(case, column) for case in CASES for column in columns(case)]


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {job: printed(*request(*job)) + "\n" for job in TIMED}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job in [("startup", ""), *TIMED] if turn % 2 else [("startup", ""), *reversed(TIMED)]:
                q, *rest = request(*job) if job[1] else (Query("c", 0, 0, 0, 0), "o", 0, 0)
                sample = wide.timing.run(program, q.text(*rest))
                if sample is None or sample.output != (wanted[job] if job[1] else "e (0,0)\n"):
                    fail(f"{job}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, *job, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)

    def cell(rows: list[dict[str, str]]) -> str:
        times = [1000 * float(row["elapsed s"]) for row in rows]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}"
    print(f"ms: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join({**WAYS, "0": "evidence alone, budget zero"}[c] for c in COLUMNS))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, c]) if (case, c) in timed else "" for c in COLUMNS))


def memory(program: Path) -> None:
    peak = landed("ca13b").peak
    print("live MB, sampled by many collections, not timed\ncase | " + " | ".join({**WAYS, "0": "evidence alone, budget zero"}[c] for c in COLUMNS))
    for case in CASES:
        cells = []
        for c in COLUMNS:
            if (case, c) not in TIMED:
                cells.append("")
                continue
            r = request(case, c)
            _, of = peak(program, r[0].text(*r[1:]), printed(*r) + "\n", "-G1", "-A256k", "-F0.1")
            cells.append(f"{float(of['max_bytes_used']) / 1e6:.2f}")
        print(f"{case} | " + " | ".join(cells), flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def copy(root: Path) -> None:
    for part in ("src", "clients", "ca28o"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))


def compiled(root: Path, *flags: str) -> Path | None:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca28o", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        return None
    return root / "out" / "Main"


def build(root: Path, *flags: str) -> Path:
    copy(root)
    return compiled(root, *flags) or fail("the driver is not compiled")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["fault"]:
            faults()
        case ["memory"]:
            with tempfile.TemporaryDirectory() as name:
                memory(build(Path(name), "-rtsopts"))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca28o" / ".hpc")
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
