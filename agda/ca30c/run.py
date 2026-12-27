#!/usr/bin/env python3
"""Step CA30C: a path tested with one walk and an index of the keys that it meets, against step CA29S's walk for each key. Compiled, compared
with an account in Python, counted and measured (doc/reports/REPORT-CA30C.md). Run by hand; the study's check covers agda/clients/CA30C and
agda/test/refused/CA30C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30c/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30c/run.py record'                the same, but write agda/ca30c/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30c/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca30c/run.py table <raw.csv>                                            the summary, from the raw samples

The account of the searches and of the queries is step CA29S's. The path is followed here once more, and the calls of both tests are
predicted from the numbers. How often a function was entered is GHC's own count (`-fhpc`), and the times are of a build without it. Needs
`agda` of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30c" / "recorded.txt"
MALFORMED: Final = ("d", "dt", "dt 1 0 1 0 1 1", "dt/ 1 0 1 0 1", "dt/ 1 0 1 0 1 1 1", "yt/ 1 0 1 0 1 1", "dy/ 1 0 1 0 1 1", "dt3/ 1 0 1 0 1 1", "dt/3 1 0 1 0 1 1", "dt/00 1 0 1 0 1 1", "dt00/ 1 0 1 0 1 1", "dt/ 1 0 x 0 1 1")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30c: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
before: Final = landed("ca29s")                          # the queries
base, wide, dependent, pruning = before.base, before.wide, before.dependent, before.pruning
Query = base.Query


# ---------------------------------------------------------------------------------------------------------------------
# The account

WAYS: Final = {"t": "CA29S's test", "f": "one walk", "i": "one walk, indexed path", "a": "CA29S's client", "w": "this client", "e": "evidence alone", "z": "settled", "o": "ordinary"}
NAMES: Final = before.NAMES


@dataclass(frozen=True)
class Asked:
    q: Query
    path: str                                            # a digit for each key of the draws, as for the decisions
    way: str
    budget: int
    fuel: int

    def text(self) -> str:
        q = self.q
        return f"{q.name}{self.way}{q.preset}/{self.path} {q.t} {q.u} {q.b} {q.c} {self.budget} {self.fuel}"


def bits_of(q: Query, path: str) -> dict[Key, bool]:
    return {k: digit == "2" for k, digit in zip(dependent.lists(base.seen(q).bare)[0], path) if digit != "0"}


@dataclass(frozen=True)
class Walk:
    """The path once through the numbers of the sum."""
    met: tuple[Key, ...]                                 # in their order, with repetitions
    read: int                                            # constructors


@cache
def walk(q: Query, path: str) -> Walk:
    guard, bits, met, read = base.seen(q).guard, bits_of(q, path), [], 0
    for i in (i for i in pruning.items(guard.total) if i is not None):
        a = guard.env[i]
        while True:
            match a:
                case pruning.Numeral(n):
                    read += n + 1
                    break
                case pruning.More(by, of):
                    read += by
                    a = of
                case pruning.Choice(k, off, on):
                    read += 1
                    met.append(k)
                    a = on if bits.get(k, True) else off
                case _:
                    fail(f"a failure on the path of {q}")
    return Walk(tuple(met), read)


def witness(q: Query, path: str) -> bool:
    return set(base.seen(q).of_sum) <= set(walk(q, path).met)


def printed(one: Asked) -> str:
    q = one.q
    if one.way in "tfi":
        return "yes" if witness(q, one.path) else "no"
    truth = base.reference(q, one.fuel)
    if one.way in "oz":
        return truth.status + truth.found
    status = base.pruned(q, one.budget, one.fuel).status
    if status == "u" and one.way != "e" and witness(q, one.path):
        status = "c"
        if truth.status != "c":
            fail(f"{one.text()}: a witness, and the search ends")
    return status + truth.found


# ---------------------------------------------------------------------------------------------------------------------
# The calls of both tests

def down(keys: Iterable[Key]) -> int:
    """To write a key into an index is a step for each bit and one more."""
    return sum(len(k) + 1 for k in keys)


def looked_up(keys: Iterable[Key], index: Iterable[Key]) -> int:
    """To look for a key goes on as long as some key of the index begins the same way."""
    nodes = {k[:n] for k in index for n in range(len(k) + 1)}
    return sum(next((n + 1 for n in range(len(k) + 1) if k[:n] not in nodes), len(k) + 1) for k in keys)


def until_missed(keys: Iterable[Key], met: set[Key]) -> Iterator[Key]:
    for k in keys:
        yield k
        if k not in met:
            return


def raw_keys(q: Query) -> list[Key]:
    """The keys as the sum reads them: each number at the last place where it comes."""
    guard = base.seen(q).guard
    places = [i for i in pruning.items(guard.total) if i is not None]
    return [k for n, i in enumerate(places) if i not in places[n + 1:] for k in pruning.keys(guard.env[i])]


def walked_per_key(q: Query, path: str) -> int:
    """CA29S: for each key, up to the first that is missed, the constructors read until it is met."""
    guard, bits, steps = base.seen(q).guard, bits_of(q, path), 0
    for key in until_missed(base.seen(q).of_sum, set(walk(q, path).met)):
        here = False
        for i in (i for i in pruning.items(guard.total) if i is not None):
            a = guard.env[i]
            while not here:
                match a:
                    case pruning.Numeral(n):
                        steps += n + 1
                        break
                    case pruning.More(by, of):
                        steps += by
                        a = of
                    case pruning.Choice(k, off, on):
                        steps += 1
                        here, a = k == key, on if bits.get(k, True) else off
            if here:
                break
    return steps


@dataclass(frozen=True)
class Work:
    per_key: int                                         # constructors that CA29S's test reads on the path
    once: int                                            # and one walk
    marking: int                                         # steps to mark what is met
    writing: int                                         # steps to write the index of the path's decisions
    looking: int | None                                  # steps to look up: bits of the path, and the keys


def expected(one: Asked) -> Work:
    q, w = one.q, walk(one.q, one.path)
    bits, met = bits_of(q, one.path), set(w.met)
    looks = one.way in "tfi" or (one.way in "aw" and base.pruned(q, one.budget, one.fuel).status == "u")
    if not looks or one.way in "ta":
        return Work(walked_per_key(q, one.path) if looks else 0, 0, 0, 0, 0 if one.way in "to" else None)
    listed = base.seen(q).of_sum if one.way == "w" else raw_keys(q)
    asked = looked_up(until_missed(listed, met), met)
    if one.way != "f":
        asked += looked_up(w.met, bits) if bits else len(w.met)
    # With an empty index each question is one step. The solver looks up in indexes of its own.
    return Work(0, w.read, down(w.met), 0 if one.way == "f" else down(bits), None if one.way == "w" else asked)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

BUDGETS: Final = (0, 2, 20)
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def paths(q: Query) -> Iterator[str]:
    """Nothing said, every path of up to five keys, and otherwise the paths that say no once."""
    n = len(dependent.lists(base.seen(q).bare)[0])
    yield ""
    if n <= 5 and not q.preset:
        yield from ("".join(digits) for digits in product("12", repeat=n) if digits)
    else:
        yield from ("0" * i + "1" + "0" * (n - i - 1) for i in range(n))


def grid() -> list[Asked]:
    asked = []
    for q in dict.fromkeys((*before.queries(), *before.preset_queries())):
        for path in paths(q):
            asked += [Asked(q, path, way, 0, 0) for way in "tfi"]
            asked += [Asked(q, path, way, k, fuel) for k in BUDGETS for fuel in range(len(base.seen(q).of_sum) + 1) for way in "aw"]
    return asked


def compared(program: object) -> Iterator[str]:
    asked = grid()
    parts = [asked[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda n: program.ask([one.text() for one in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    bad = [(one, line) for part, lines in zip(parts, got, strict=True) for one, line in zip(part, lines, strict=True) if line != printed(one)]
    if bad:
        one, line = bad[0]
        fail(f"{len(bad)} replies differ, the first for {one.text()}: {line!r}, expected {printed(one)!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} requests, {sum(bool(one.q.preset.strip('0')) for one in asked)} of them after decisions; {len(MALFORMED)} malformed requests refused"
    yield "query | paths | witnesses | a path that isn't one meets some of the keys, all but one | the client: status unknown by the evidence | then told as cut"
    rows: dict[str, Counter[str]] = {}
    for one in asked:
        row, keys = rows.setdefault(one.q.name, Counter()), set(base.seen(one.q).of_sum)
        if one.way == "i":
            missed = len(keys - set(walk(one.q, one.path).met))
            row.update({"paths": 1, "yes": missed == 0, "some": 0 < missed < len(keys), "one": missed == 1})
        elif one.way == "w" and base.pruned(one.q, one.budget, one.fuel).status == "u":
            row.update({"unknown": 1, "told": witness(one.q, one.path)})
    for name, row in rows.items():
        yield f"{NAMES[name]} | {row['paths']} | {row['yes']} | {row['some']}, {row['one']} | {row['unknown']} | {row['told']}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

def last_missed(keys: int) -> str:
    """The path says no at the last key but one, so it never comes to the last."""
    return "0" * (keys - 2) + "1"


CASES: Final = {
    "weighed up to 40": (Query("d", 999, 0, 40, 0), "", 8, 20),
    "weighed up to 120": (Query("d", 999, 0, 120, 0), "", 8, 60),
    "weighed up to 120, last key missed": (Query("d", 999, 0, 120, 0), last_missed(120), 8, 60),
    "weighed up to 120, path as 120 decisions": (Query("d", 999, 0, 120, 0), "2" * 120, 8, 60),
    "change up to 120 and 60": (Query("c", 999, 0, 120, 60), "", 8, 60),
    "kept-and-read up to 120": (Query("r", 999, 0, 120, 0), "", 8, 60),
    "crossed, opposite occurrences": (Query("x", 9, 0, 0, 0), "", 8, 2)}
COUNTED: Final = {"per key": ("CA29S.Meet", "on'63'"), "once": ("CA30C.Once", "along"), "marking": ("CA30C.Once", "mark"), "writing": ("CA19G.Index", "insert"),
                  "looking": ("CA19G.Index", "find"), "comparing": ("Kics.Runtime", "sameID"), "ordinary": ("Kics.Runtime", "search")}


def request(case: str, way: str) -> Asked:
    q, path, budget, fuel = CASES[case]
    return Asked(q, path, way, budget, fuel)


def counted(program: object) -> Iterator[str]:
    jobs = [(case, way) for case in CASES for way in WAYS]

    def one(job: tuple[str, str]) -> dict[str, int]:
        asked = request(*job)
        file = program.path.parent / f"{list(CASES).index(job[0])}{job[1]}.tix"
        if (got := program.ask([asked.text()], file)[0]) != printed(asked):
            fail(f"{asked.text()}: the program prints {got[:200]!r}; expected {printed(asked)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "constructors read on the path / steps in an index / bits of keys compared. The last two are of the whole request"
    yield "case | reply | " + " | ".join(WAYS.values())
    for case in CASES:
        cells = []
        for way in WAYS:
            work, asked = done[case, way], request(case, way)
            want = expected(asked)
            # The written index of the path is counted with those of the program and of the solver.
            wrong = work["per key"] != want.per_key or work["once"] != want.once
            # Where a key is missed, the marks that nobody looked at were never made.
            wrong |= work["marking"] > want.marking or (work["marking"] < want.marking and witness(asked.q, asked.path))
            wrong |= asked.path == "" and way in "tfi" and (work["looking"] != want.looking or work["writing"] != want.writing)
            wrong |= way in "tfiaw" and work["ordinary"] != 0
            if wrong:
                fail(f"{case}, {way}: counted {work}, but the account has {want}")
            cells.append(f"{work['per key'] + work['once']} / {work['marking'] + work['writing'] + work['looking']} / {work['comparing']}")
        extra = done[case, "w"]["looking"] - done[case, "e"]["looking"]
        q, path, *_ = CASES[case]
        bits, met = bits_of(q, path), walk(q, path).met
        if base.pruned(q, *CASES[case][2:]).status == "u" and path == "" and extra != (more := looked_up(until_missed(base.seen(q).of_sum, set(met)), met) + len(met)):
            fail(f"{case}: the client looks up {extra} steps more, but the account has {more}")
        yield f"{case} | {printed(request(case, 'i'))}, {printed(request(case, 'e'))[0]}, {printed(request(case, 'w'))[0]} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [(case, way) for case in CASES for way in WAYS]


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {job: printed(request(*job)) + "\n" for job in TIMED}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job in [("startup", ""), *TIMED] if turn % 2 else [("startup", ""), *reversed(TIMED)]:
                text = request(*job).text() if job[1] else "co/ 0 0 0 0 0 0"
                sample = wide.timing.run(program, text)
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
    print(f"ms: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(WAYS.values()))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, way]) for way in WAYS))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca30c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca30c", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca30c" / ".hpc")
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
