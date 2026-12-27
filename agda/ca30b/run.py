#!/usr/bin/env python3
"""Step CA30B: is there a witness, and does a search that is cut with fuel for all keys but one give one? Compiled, compared with an
account in Python that tries every path, counted and measured (doc/reports/REPORT-CA30B.md). Run by hand; the study's check covers
agda/clients/CA30B and agda/test/refused/CA30B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30b/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30b/run.py record'                the same, but write agda/ca30b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca30b/run.py table <raw.csv>                                            the summary, from the raw samples

The queries of step CA29S are taken from its script, and so is the account of the searches, which is step CA28O's. The decisions are not
taken here: the price is that of the query as it was. How often a function was entered is GHC's own count (`-fhpc`), and the times are
of a build without it. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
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
from dataclasses import dataclass, replace
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30b" / "recorded.txt"
MALFORMED: Final = ("p", "pf", "pf 1 1 1", "pf 1 1 1 1 1", "yf 1 1 1 1", "py 1 1 1 1", "pf3 1 1 1 1", "pf0000 1 1 1 1", "pf 1 x 1 1")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30b: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
earlier: Final = landed("ca29s")                         # its queries, and CA28O's account of the searches
base, wide, dependent, pruning = earlier.base, earlier.wide, earlier.dependent, earlier.pruning
Query = base.Query


# ---------------------------------------------------------------------------------------------------------------------
# The account

NAMES: Final = {"p": "both-after", "o": "one-after", "s": "spare-after", "d": "weighed", "c": "change", "b": "bundle", "x": "crossed", "r": "kept-and-read", "k": "kept-only"}
WAYS: Final = {"f": "ordinary search", "g": "search of the guard alone", "w": "is there a witness?"}
landed_guard: Final = base.bare_guard


def bare_guard(q: Query) -> object:
    Var, Plus, Numeral, Choice = pruning.Var, pruning.Plus, pruning.Numeral, pruning.Choice
    first, second, third = (False, False), (False, False, True), (False, False, True, True)

    def coin(key: Key) -> object:
        return Choice(key, Numeral(0), Numeral(1))
    match q.name:
        case "p" | "o":
            u, v = dependent.up_to(first, Numeral(q.b)), dependent.up_to(second, Numeral(q.c))
            y = Choice(third, u, v)
            return pruning.Guard(Var(3), q.t, (u, v, coin(third), y), (u, v) if q.name == "p" else (y, y))
        case "s":
            y, z, w = Choice(first, coin((False, *second)), Numeral(0)), Choice(first, Numeral(0), coin((False, *third))), coin((False, *third, True))
            return pruning.Guard(Plus(Var(1), Var(2)), q.t, (coin(first), y, z, w), (y, w))
    return landed_guard(q)


base.bare_guard = bare_guard                             # so the landed account knows the new queries


@cache
def alone(q: Query) -> object:
    zero = pruning.Numeral(0)
    return replace(bare_guard(q), pair=(zero, zero))


@dataclass(frozen=True)
class Walk:
    met: frozenset[Key]                                  # in the numbers of the sum
    behind: frozenset[Key]                               # in the answer, if the path pays


def followed(a: object, bit: dict[Key, bool], keys: set[Key]) -> int | None:
    value = 0
    while not isinstance(a, pruning.Numeral):
        match a:
            case pruning.Choice(k, off, on):
                keys.add(k)
                a = on if bit[k] else off
            case pruning.More(by, of):
                value += by
                a = of
            case _:
                return None
    return value + a.value


def walked(guard: object, bit: dict[Key, bool]) -> Walk:
    met: set[Key] = set()
    behind: set[Key] = set()
    paid = 0
    for i in pruning.items(guard.total):
        worth = 1 if i is None else followed(guard.env[i], bit, met)
        if worth is None:
            return Walk(frozenset(met), frozenset())
        paid += worth
    if paid == guard.target:
        for a in guard.pair:
            if followed(a, bit, behind) is None:
                break
    return Walk(frozenset(met), frozenset(behind))


@dataclass(frozen=True)
class Facts:
    price: int                                           # open keys of the evidence
    covered: bool                                        # the answer has no others
    witness: bool                                        # some path meets them all in the guard
    full: bool                                           # some path asks for them all, there or behind it


@cache
def facts(q: Query) -> Facts:
    guard = bare_guard(q)
    decided = base.decided_of(q, guard)
    listed = set(dependent.lists(guard)[1])
    due = listed - decided.keys()
    answer = {k for a in guard.pair for k in pruning.keys(a)}
    free = sorted((listed | answer) - decided.keys())
    walks = [walked(guard, decided | dict(zip(free, bits))) for bits in product((False, True), repeat=len(free))]
    return Facts(len(due), answer <= listed, any(due <= w.met for w in walks), any(due <= w.met | w.behind for w in walks))


@cache
def searched(q: Query, bare: bool, fuel: int) -> object:
    return pruning.go(alone(q) if bare else bare_guard(q), fuel, None, tuple(base.decided_of(q, bare_guard(q)).items()))


def printed(q: Query, way: str, fuel: int) -> str:
    if way == "w":
        return "yes" if facts(q).witness else "no"
    return "c" if searched(q, way == "g", fuel).cut else "e"


def text(q: Query, way: str, fuel: int) -> str:
    return f"{q.name}{way}{q.preset} {q.t} {q.b} {q.c} {fuel}"


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def queries() -> Iterator[Query]:
    yield from (q for q in earlier.queries() if len(dependent.lists(bare_guard(q))[0]) <= 8)
    yield from (Query(name, t, 0, b, c) for name in "po" for b, c in product(range(4), range(4)) for t in range(max(b, c) + 2))
    yield from (Query("s", t, 0, 0, 0) for t in range(4))


def preset_queries() -> Iterator[Query]:
    """Every choice of decisions for some small queries."""
    yield from earlier.preset_queries()
    small = [Query(name, t, 0, b, c) for name in "po" for b, c in ((1, 1), (2, 1), (1, 2)) for t in range(4)] + [Query("s", t, 0, 0, 0) for t in range(4)]
    for q in small:
        for digits in product("012", repeat=len(dependent.lists(bare_guard(q))[0])):
            yield Query(q.name, q.t, q.u, q.b, q.c, "".join(digits))


PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def every() -> list[Query]:
    return [*queries(), *preset_queries()]


def grid() -> list[tuple[Query, str, int]]:
    return [(q, way, fuel) for q in every() for way in WAYS for fuel in (range(facts(q).price + 2) if way != "w" else (0,))]


def compared(program: object) -> Iterator[str]:
    asked = grid()
    parts = [asked[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda n: program.ask([text(*one) for one in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    bad = [(one, line) for part, lines in zip(parts, got, strict=True) for one, line in zip(part, lines, strict=True) if line != printed(*one)]
    if bad:
        fail(f"{len(bad)} replies differ, the first for {text(*bad[0][0])}: {bad[0][1]!r}, expected {printed(*bad[0][0])!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} requests, {sum(bool(q.preset.strip('0')) for q, *_ in asked)} of them after decisions; {len(MALFORMED)} malformed requests refused"
    yield from converse()
    yield from client()


def converse() -> Iterator[str]:
    """All paths are tried, and the two searches get fuel for all open keys of the evidence but one."""
    rows: Counter[tuple[str, bool, bool, bool, bool, bool]] = Counter()
    for q in every():
        f = facts(q)
        if f.price == 0:
            continue
        cut, cut_alone = searched(q, False, f.price - 1).cut, searched(q, True, f.price - 1).cut
        if cut_alone != f.witness or (f.covered and cut != f.full) or (f.full and not cut):
            fail(f"{q}: {f}, cut {cut}, the guard alone {cut_alone}")
        rows[q.name, f.covered, cut, cut_alone, f.witness, f.full] += 1
    yield "query | the evidence has all keys of the answer | search cut | guard alone cut | a path is a witness | a path asks for all keys | queries"
    for (name, *flags), count in sorted(rows.items()):
        yield f"{NAMES[name]} | " + " | ".join("yes" if flag else "no" for flag in flags) + f" | {count}"


def client() -> Iterator[str]:
    """The same fuel in the client, which takes the decisions first. Does it ever not know a cut without a witness?"""
    seen: Counter[str] = Counter()
    for q in every():
        s = base.seen(q)
        if not s.of_sum or not set(s.draws) >= {k for a in s.guard.pair for k in pruning.keys(a)}:
            continue
        covered = {k for a in s.guard.pair for k in pruning.keys(a)} <= set(s.of_sum)
        fuel = len(s.of_sum) - 1
        for budget in (0, 1, 2, 20):
            if base.pruned(q, budget, fuel).status == "u" and base.reference(q, fuel).status == "c":
                seen["covered" if covered else "not covered", earlier.some_path(q)] += 1
    if seen["covered", False]:
        fail("the client doesn't know, the search is cut, and there is no witness")
    yield "the client doesn't know the status, and the search is cut: " + "; ".join(f"{what}, {'a' if there else 'no'} witness: {n}" for (what, there), n in sorted(seen.items()))


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "both-after, 0 is due": Query("p", 0, 0, 40, 40),
    "both-after, nothing pays": Query("p", 99, 0, 40, 40),
    "weighed": Query("d", 999, 0, 40, 0),
    "weighed, long": Query("d", 999, 0, 80, 0),
    "change": Query("c", 999, 0, 40, 40)}
FUEL: Final = {"both-after, 0 is due": 80, "both-after, nothing pays": 80, "weighed": 39, "weighed, long": 79, "change": 79}
REPLIES: Final = {"both-after, 0 is due": "c e no", "both-after, nothing pays": "e e no", "weighed": "c c yes", "weighed, long": "c c yes", "change": "c c yes"}


def expected(case: str, way: str) -> str:
    """By hand, because trying every path takes too long here. `counted` compares the searches with the account."""
    return REPLIES[case].split()[list(WAYS).index(way)]


def counted(program: object) -> Iterator[str]:
    yield "calls of the ordinary search, in the program and in the account"
    yield "case, fuel for all keys but one | " + " | ".join(WAYS.values())
    for case, q in CASES.items():
        cells = []
        for way in WAYS:
            file = program.path.parent / "count.tix"
            if (got := program.ask([text(q, way, FUEL[case])], file)[0]) != expected(case, way):
                fail(f"{case}, {way}: {got}")
            calls = wide.entered(program, file.read_text(), "Kics.Runtime", "search")
            want = searched(q, way != "f", FUEL[case])
            if calls != want.visits or (way != "w" and got != printed(q, way, FUEL[case])):
                fail(f"{case}, {way}: {calls} calls, the account has {want.visits}")
            cells.append(f"{got}, {calls}")
        yield f"{case}, {FUEL[case]} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way) for case in CASES for way in WAYS]


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for case, way in [("startup", ""), *TIMED] if turn % 2 else [("startup", ""), *reversed(TIMED)]:
                asked, want = (text(CASES[case], way, FUEL[case]), expected(case, way)) if way else ("cf 0 0 0 0", "e")
                sample = wide.timing.run(program, asked)
                if sample is None or sample.output != want + "\n":
                    fail(f"{case}, {way}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, case, way, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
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
    print(f"ms: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(WAYS.values()))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, c]) if (case, c) in timed else "" for c in WAYS))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca30b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca30b", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca30b" / ".hpc")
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
