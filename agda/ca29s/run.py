#!/usr/bin/env python3
"""Step CA29S: an unknown status told as "cut" where a key is repeated, against step CA28O, which refuses repeated keys, against a second
search and the ordinary one. Compiled, compared with an account in Python, counted and measured (doc/reports/REPORT-CA29S.md). Run by
hand; the study's check covers agda/clients/CA29S and agda/test/refused/CA29S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29s/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29s/run.py record'                the same, but write agda/ca29s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29s/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca29s/run.py table <raw.csv>                                            the summary, from the raw samples

The account of the searches is step CA28O's. Whether a path is a witness is found here by following it, and whether any path is one by
following all of them. How often a function was entered is GHC's own count (`-fhpc`), and the times are of a build without it. Needs
`agda` of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29s" / "recorded.txt"
MALFORMED: Final = ("d", "da", "da 1 0 1 1 1", "da 1 0 1 1 1 1 1", "ya 1 0 1 0 1 1", "dy 1 0 1 0 1 1", "da3 1 0 1 0 1 1", "da00 1 0 1 0 1 1", "cc 1 0 1 1 1 1", "xc 1 0 0 0 1 1", "da 1 0 x 0 1 1")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29s: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
base: Final = landed("ca28o")                            # the account of the searches
wide, dependent, pruning = base.wide, base.dependent, base.pruning
Query = base.Query


# ---------------------------------------------------------------------------------------------------------------------
# The account

WAYS: Final = {"c": "with the witness", "a": "path tried", "n": "CA28O, same path", "e": "evidence alone", "z": "settled", "o": "ordinary", "v": "before the decisions"}
NAMES: Final = {"d": "weighed, a computed number", "c": "change, a chain", "b": "bundle, a dependent draw", "x": "crossed, two draws that exclude each other",
                "r": "kept-and-read", "k": "kept-only"}
landed_guard: Final[Callable[..., object]] = base.bare_guard


def bare_guard(q: Query) -> object:
    Var, Plus, Numeral, Choice = pruning.Var, pruning.Plus, pruning.Numeral, pruning.Choice
    first = (False, False)
    match q.name:
        case "x":
            coins = [Choice((False, False, False, True, *more), Numeral(0), Numeral(1)) for more in ((), (True,))]
            y, z = Choice(first, coins[0], Numeral(0)), Choice(first, Numeral(0), coins[1])
            return pruning.Guard(Plus(Var(1), Plus(Var(2), Var(2))), q.t, (Choice(first, Numeral(0), Numeral(1)), y, z), (y, z))
        case "r" | "k":
            w, coin = dependent.up_to(first, Numeral(q.b)), (False, False, True)
            x = Choice(coin, Numeral(0), w)
            total = Plus(Var(2), Plus(Var(0), Var(0))) if q.name == "r" else Var(2)
            return pruning.Guard(total, q.t, (w, Choice(coin, Numeral(0), Numeral(1)), x), (x, w if q.name == "r" else x))
    return landed_guard(q)


base.bare_guard = bare_guard                             # so CA28O's account knows the new queries


def met(guard: object, bit: Callable[[Key], bool]) -> set[Key]:
    """The keys that this path meets in the numbers of the sum. Behind a failure it reads none."""
    keys = set()
    for i in pruning.items(guard.total):
        if i is None:
            continue
        a = guard.env[i]
        while not isinstance(a, pruning.Numeral):
            match a:
                case pruning.Choice(k, off, on):
                    keys.add(k)
                    a = on if bit(k) else off
                case pruning.More(_, of):
                    a = of
                case _:
                    return keys
    return keys


@cache
def goes_on(q: Query) -> bool:
    """With the decisions taken: does the path that always goes on meet every key of the evidence?"""
    s = base.seen(q)
    return set(s.of_sum) <= met(s.guard, lambda _: True)


@cache
def before(q: Query) -> bool:
    """While they are not taken: does the path that follows them, and goes on elsewhere, meet every key that is open?"""
    s = base.seen(q)
    decided = dict(s.decided)
    return {k for k in dependent.lists(s.bare)[1] if k not in decided} <= met(s.bare, lambda k: decided.get(k, True))


@cache
def some_path(q: Query) -> bool:
    """The same as `goes_on` for any path, all of them tried."""
    s = base.seen(q)
    return any(set(s.of_sum) <= met(s.guard, dict(zip(s.of_sum, bits)).__getitem__) for bits in product((False, True), repeat=len(s.of_sum)))


def printed(q: Query, way: str, budget: int, fuel: int) -> str:
    if way == "v":
        return "yes" if before(q) else "no"
    truth = base.reference(q, fuel)
    if way in "coz":
        return truth.status + truth.found
    status = base.pruned(q, budget, fuel).status
    if status == "u" and (goes_on(q) if way == "a" else way == "n" and base.seen(q).certifies(None)):
        status = "c"
        if truth.status != "c":
            fail(f"{q}, {fuel}: a witness, and the search ends")
    return status + truth.found


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def queries() -> Iterator[Query]:
    yield from (Query("d", t, 0, b, 0) for b in range(5) for t in range(4 * b + 5))
    yield from (Query("c", t, 0, b, c) for b, c in product(range(4), range(3)) for t in range(b + 2 * c + 2))
    yield from (Query("b", t, 0, b, c) for b, c, t in product(range(3), range(2), range(9)))
    yield from (Query("x", t, 0, 0, 0) for t in range(5))
    yield from (Query(name, t, 0, b, 0) for name in "rk" for b in range(4) for t in range(3 * b + 2))


def preset_queries() -> Iterator[Query]:
    """Every choice of decisions for some small queries."""
    small = [Query("d", t, 0, 3, 0) for t in range(17)] + [Query("c", t, 0, 2, 2) for t in range(8)] + [Query("b", t, 0, 2, 0) for t in range(8)] \
        + [Query("x", t, 0, 0, 0) for t in range(4)] + [Query(name, t, 0, 2, 0) for name in "rk" for t in range(8)]
    for q in small:
        for digits in product("012", repeat=len(dependent.lists(bare_guard(q))[0])):
            yield Query(q.name, q.t, q.u, q.b, q.c, "".join(digits))


BUDGETS: Final = (0, 1, 2, 20)
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def grid() -> list[tuple[Query, str, int, int]]:
    return [(q, way, k, fuel) for q in (*queries(), *preset_queries()) for k in BUDGETS for fuel in range(len(base.seen(q).draws) + 2)
            for way in WAYS if (way != "c" or q.name == "d") and (way != "v" or (k, fuel) == (0, 0))]


def compared(program: object) -> Iterator[str]:
    asked = grid()
    parts = [asked[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda n: program.ask([q.text(way, k, m) for q, way, k, m in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    bad = [(one, line) for part, lines in zip(parts, got, strict=True) for one, line in zip(part, lines, strict=True) if line != printed(*one)]
    if bad:
        (q, *rest), line = bad[0]
        fail(f"{len(bad)} replies differ, the first for {q.text(*rest)}: {line!r}, expected {printed(q, *rest)!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} requests, {sum(bool(q.preset.strip('0')) for q, *_ in asked)} of them after decisions; {len(MALFORMED)} malformed requests refused"
    yield "query | choices of arguments, decisions, budget and fuel | unknown by the evidence | then told as cut here | by CA28O | unknown although the search ends"
    rows: dict[tuple[str, bool], Counter[str]] = {}
    for q, way, k, fuel in asked:
        if way != "e":
            continue
        row = rows.setdefault((q.name, bool(q.preset)), Counter())
        row["all"] += 1
        if base.pruned(q, k, fuel).status == "u":
            row["unknown"] += 1
            row["here"] += goes_on(q)
            row["landed"] += base.seen(q).certifies(None)
            row["ends"] += base.reference(q, fuel).status == "e"
    for (name, preset), row in rows.items():
        yield f"{NAMES[name]}{', after decisions' if preset else ''} | " + " | ".join(str(row[c]) for c in ("all", "unknown", "here", "landed", "ends"))
    yield from existing()


def existing() -> Iterator[str]:
    """Is a witness more than enough? All paths are tried, and the search is given fuel for all keys of the sum but one."""
    seen: Counter[tuple[str, bool, bool, bool]] = Counter()
    for q in (*queries(), *preset_queries()):
        if keys := len(base.seen(q).of_sum):
            seen[q.name, some_path(q), goes_on(q), base.reference(q, keys - 1).status == "c"] += 1
    yield "query | a path is a witness | the path that goes on is one | cut with fuel for all keys but one | queries"
    for (name, *flags), count in sorted(seen.items()):
        if flags[0] != flags[2]:
            fail(f"{name}: a witness and the search don't agree")
        yield f"{NAMES[name]} | " + " | ".join("yes" if flag else "no" for flag in flags) + f" | {count}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "weighed, nothing pays, cut": (Query("d", 999, 0, 40, 0), 8, 20),
    "weighed, one answer, cut": (Query("d", 143, 0, 40, 0), 8, 20),
    "weighed, long, cut": (Query("d", 999, 0, 120, 0), 8, 60),
    "weighed, long, ends": (Query("d", 999, 0, 120, 0), 8, 120),
    "kept-and-read, cut": (Query("r", 999, 0, 40, 0), 8, 20),
    "change, cut": (Query("c", 300, 0, 40, 20), 8, 20)}
COLUMNS: Final = ("c", "a", "n", "e", "z", "o")
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "constraints": ("CA13H.Store", "tell"), "path": ("CA29S.Meet", "on'63'"), "ordinary": ("Kics.Runtime", "search")}


def request(case: str, column: str) -> tuple[Query, str, int, int]:
    q, budget, fuel = CASES[case]
    return q, column, budget, fuel


def columns(case: str) -> Iterator[str]:
    yield from (c for c in COLUMNS if c != "c" or CASES[case][0].name == "d")


def path_steps(q: Query) -> int:
    """For each key of the evidence, the constructors that are read until it is met."""
    s = base.seen(q)
    steps = 0
    for key in s.of_sum:
        for i in (i for i in pruning.items(s.guard.total) if i is not None):
            a, here = s.guard.env[i], False
            while not here:
                match a:
                    case pruning.Numeral(n):
                        steps += n + 1
                        break
                    case pruning.More(by, of):
                        steps += by
                        a = of
                    case pruning.Choice(k, _, on):
                        steps += 1
                        here, a = k == key, on
                    case _:
                        fail("a failure in a timed query")
            if here:
                break
    return steps


def counted(program: object) -> Iterator[str]:
    jobs = [(case, column) for case in CASES for column in columns(case)]

    def one(job: tuple[str, str]) -> dict[str, int]:
        q, *rest = request(*job)
        text = q.text(*rest)
        file = program.path.parent / f"{text.replace(' ', '-')}.tix"
        if (got := program.ask([text], file)[0]) != printed(q, *rest):
            fail(f"{text}: the program prints {got[:200]!r}; expected {printed(q, *rest)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "calls of the search with a solver / constraints looked at / constructors read on the path / calls of the ordinary search"
    yield "case | reply | " + " | ".join(WAYS[c] for c in COLUMNS)
    for case in CASES:
        q, budget, fuel = CASES[case]
        a = base.pruned(q, budget, fuel)
        cells = []
        for column in COLUMNS:
            if (case, column) not in done:
                cells.append("")
                continue
            work = done[case, column]
            unknown = a.status == "u"
            want = {"constraints": 0 if column == "o" else a.looked, "path": path_steps(q) if column == "a" and unknown else 0}
            second = column == "o" or (column == "z" and unknown)
            if any(work[what] != n for what, n in want.items()) or (work["ordinary"] > 0) != second or (column != "o" and work["nodes"] < a.visits) or (column == "o") != (work["nodes"] == 0):
                fail(f"{case}, {column}: counted {work}, but the account has {want}, {a}")
            cells.append(" / ".join(map(str, work.values())))
        truth = base.reference(q, fuel)
        yield f"{case} | {truth.status}, {truth.found.count('(')} answers; the evidence says {a.status} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# Times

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
    print(f"ms: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(WAYS[c] for c in COLUMNS))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, c]) if (case, c) in timed else "" for c in COLUMNS))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca29s"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca29s", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca29s" / ".hpc")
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
