#!/usr/bin/env python3
"""Step CA31C: a hunt for a path that proves "cut", with a given number of probes. The hunt alone, and the client that hunts before it settles
by the original search, against immediate settlement, CA30C's client with a path, CA29Q's and the ordinary search. Compiled, compared with
an account in Python, counted and measured (doc/reports/REPORT-CA31C.md). Run by hand; the study's check covers agda/clients/CA31C and
agda/test/refused/CA31C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31c/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31c/run.py record'                the same, but write agda/ca31c/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31c/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca31c/run.py table <raw.csv>                                            the summary, from the raw samples

The questions and the account of the searches are step CA30Q's. The hunt is told here in its own way: each step goes from the start of the
numbers, with a table of bits, and what is decided at once is found by trying all completions. How often a function was entered is GHC's
own count (`-fhpc`), and the times are of a build without it. Needs `agda` of the study's pin, works on a copy; run nothing else while it
measures.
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
RECORDED: Final = HERE / "ca31c" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31c: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
desk: Final = landed("ca30q")
base, wide, dependent, pruning = desk.base, desk.wide, desk.dependent, desk.pruning
Ask = desk.Ask
Key = tuple[bool, ...]


# ---------------------------------------------------------------------------------------------------------------------
# The account

landed_guard: Final = base.bare_guard


def bare_guard(q: object) -> object:
    """CA30B's two queries besides CA30Q's: the guard reads one of two draws, and the answer has both, or only that one."""
    if q.name not in "po":
        return landed_guard(q)
    which = (False, False, True, True)
    u, v = dependent.up_to((False, False), pruning.Numeral(q.b)), dependent.up_to((False, False, True), pruning.Numeral(q.c))
    y = pruning.Choice(which, u, v)
    return pruning.Guard(pruning.Var(3), q.t, (u, v, pruning.Choice(which, pruning.Numeral(0), pruning.Numeral(1)), y), (u, v) if q.name == "p" else (y, y))


base.bare_guard = bare_guard                             # so the landed accounts know them
NAMES: Final = {**desk.NAMES, "p": "both-after, an answer with more keys than its guard", "o": "one-after, the same guard"}


@dataclass(frozen=True)
class Hunt:
    says: str                                            # p a path, n none, s stopped
    probes: int
    steps: int                                           # choices that were passed on the way
    failed: int                                          # probes that found nothing


def next_key(guard: object, bits: dict[Key, bool]) -> tuple[Key | None, int]:
    """The first key without a bit on this path through the sum, if it comes to one, and the choices before it"""
    passed = 0
    for a in (guard.env[i] for i in pruning.items(guard.total) if i is not None):
        while not isinstance(a, pruning.Numeral):
            match a:
                case pruning.More(_, of):
                    a = of
                case pruning.Choice(k, off, on):
                    if k not in bits:
                        return k, passed
                    passed += 1
                    a = on if bits[k] else off
                case _:
                    return None, passed
    return None, passed


def meets_all(guard: object, due: int, bits: dict[Key, bool]) -> bool:
    if len(bits) == due:
        return True
    key, _ = next_key(guard, bits)
    return key is not None and any(meets_all(guard, due, {**bits, key: bit}) for bit in (True, False))


@cache
def hunt(query: object, path: str, probes: int, few: int) -> Hunt:
    s = base.seen(query)
    due, guide = len(s.of_sum), desk.paths.bits_of(query, path)
    line: list[tuple[dict[Key, bool], int]] = [({}, 0)]
    steps = 0
    for used in range(probes + 1):
        if not line:
            return Hunt("n", used, steps, used)
        if used == probes:
            break
        bits, before = line.pop(0)
        while due - len(bits) > few and len(bits) < due:
            key, passed = next_key(s.guard, bits)
            steps += passed - before
            before = passed
            if key is None:
                break
            steps, before = steps + 1, before + 1
            bit = guide.get(key, True)
            line.append(({**bits, key: not bit}, before))
            bits = {**bits, key: bit}
        else:
            if meets_all(s.guard, due, bits):
                return Hunt("p", used + 1, steps, used)
    return Hunt("s", probes, steps, probes)


@dataclass(frozen=True)
class Limits:
    probes: int
    few: int

    def text(self, a: Ask, way: str) -> str:
        return f"{a.text(way)} {self.probes} {self.few}"


def printed(a: Ask, limits: Limits, way: str) -> str:
    if way in "sh":
        status, found = desk.truth(a)
        if way == "h" and (said := base.pruned(a.query, a.budget, a.fuel).status) == "u":
            if hunt(a.query, a.path, limits.probes, limits.few).says != "p":
                return "u" + found
            if status != "c":
                fail(f"{a}: a witness, and the search ends")
        return status + found
    if way == "f":
        h = hunt(a.query, a.path, limits.probes, limits.few)
        return h.says if h.says == "s" else f"{h.says} {h.probes}"
    return desk.printed(a, way)


def right(a: Ask, limits: Limits, way: str, line: str) -> bool:
    """For a path that is shown, its own keys are looked at."""
    if way != "F":
        return line == printed(a, limits, way)
    said, _, digits = line.rpartition(" ") if line.startswith("p") else (line, "", "")
    if said != printed(a, limits, "f"):
        return False
    if not digits:
        return said[0] != "p" or not dependent.lists(bare_guard(a.query))[0]
    s, bits = base.seen(a.query), desk.paths.bits_of(a.query, digits)
    met: dict[Key, bool] = {}
    while (key := next_key(s.guard, met)[0]) is not None:
        met[key] = bits[key]
    return set(met) == set(s.of_sum)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

HUNTS: Final = (*(Limits(n, r) for n in (0, 1, 2, 3, 4, 6, 9, 1000) for r in (0, 2, 3)), Limits(1, 99), Limits(1000, 1))
CLIENTS: Final = (Limits(0, 0), Limits(1, 0), Limits(3, 0), Limits(2, 2), Limits(1000, 0))
MALFORMED: Final = ("c", "cs", "cs 9 1 1 1 1 1 1", "cs/ 9 1 1 1 1", "cs/ 9 1 1 1 1 1", "cs/ 9 1 1 1 1 1 1 1", "ys/ 9 1 1 1 1 1 1", "cy/ 9 1 1 1 1 1 1", "cs3/ 9 1 1 1 1 1 1", "cs/3 9 1 1 1 1 1 1", "cf000/ 9 1 1 1 1 1 1", "cs/ 9 x 1 1 1 1 1")


def questions() -> Iterator[tuple[str, int, int, int]]:
    yield from (q for q in desk.questions() if q[0] != "a")
    yield from ((name, t, b, c) for name in "po" for b, c in product(range(3), range(3)) for t in range(max(b, c) + 2))


SMALL: Final = (*(q for q in desk.SMALL if q[0] != "a"), *((name, t, b, c) for name in "po" for b, c in ((1, 1), (2, 1)) for t in range(3)))


def asked() -> Iterator[tuple[Ask, Limits, str]]:
    for q in questions():
        keys = desk.keys_of(*q)
        for path in desk.named_paths(keys):
            yield from ((Ask(*q, 0, 0, "", path), limits, way) for limits in HUNTS for way in "fF")
        yield from ((Ask(*q, k, fuel), limits, way) for k in desk.BUDGETS for fuel in range(keys + 2) for limits in CLIENTS for way in "sh")
    for q in SMALL:
        keys = desk.keys_of(*q)
        for digits in ("".join(d) for d in product("012", repeat=keys) if any(x != "0" for x in d)):
            yield from ((Ask(*q, 0, 0, digits), limits, "F") for limits in HUNTS[::4])
            yield from ((Ask(*q, 2, fuel, digits), limits, way) for fuel in range(min(keys, 4) + 1) for limits in CLIENTS[1:3] for way in "sh")


def compared(program: object) -> Iterator[str]:
    asks = list(asked())

    def part(n: int) -> list[str]:
        mine = asks[n::desk.PARTS]
        got = program.ask([limits.text(a, way) for a, limits, way in mine], program.path.parent / f"part-{n}.tix")
        return [f"{limits.text(a, way)}: {line!r}, expected {printed(a, limits, 'f' if way == 'F' else way)!r}" for (a, limits, way), line in zip(mine, got, strict=True) if not right(a, limits, way, line)]
    with ThreadPoolExecutor(4) as pool:
        bad = [line for some in pool.map(part, range(desk.PARTS)) for line in some]
    if bad:
        fail(f"{len(bad)} replies differ, the first for {bad[0]}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asks)} requests, {sum(way in 'fF' for *_, way in asks)} of them hunts alone, {sum(not a.fresh for a, *_ in asks)} after decisions; {len(MALFORMED)} malformed requests refused"
    yield "question | arguments | the first probe finds a path, a later one does, there is none | the most probes for a path, and to know that there is none"
    rows: dict[str, list[Hunt]] = {}
    for q in questions():
        rows.setdefault(q[0], []).append(hunt(Ask(*q, 0, 0).query, "", 1000, 0))
    for name, hunts in rows.items():
        there, none = [h.probes for h in hunts if h.says == "p"], [h.probes for h in hunts if h.says == "n"]
        yield f"{NAMES[name]} | {len(hunts)} | {sum(p == 1 for p in there)}, {sum(p > 1 for p in there)}, {len(none)} | {max(there, default=0)}, {max(none, default=0)}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "computed, up to 120, cut": Ask("d", 999, 120, 0, 8, 60),
    "the same, a guide that misses": Ask("d", 999, 120, 0, 8, 60, "", "1"),
    "dependent, long, cut": Ask("b", 999, 1, 150, 8, 100),
    "dependent, up to 2, no path, cut": Ask("b", 999, 2, 60, 8, 40),
    "dependent, no answers, ends": Ask("b", 999, 20, 10, 8, 32),
    "dependent, no answers, cut": Ask("b", 999, 20, 10, 8, 16),
    "dependent, 62 answers, cut": Ask("b", 40, 20, 10, 8, 28),
    "both-after, ends": Ask("p", 99, 40, 40, 8, 80),
    "both-after, cut": Ask("p", 99, 40, 40, 8, 30)}
SHOWN: Final = {"at once": ("s", Limits(0, 0)), "1 probe": ("s", Limits(1, 0)), "2 probes": ("s", Limits(2, 0)), "16 probes": ("s", Limits(16, 0)), "128 probes": ("s", Limits(128, 0)),
                "16 probes, 8 keys": ("s", Limits(16, 8)), "a path tried": ("i", Limits(0, 0)), "CA29Q's client": ("a", Limits(0, 0)), "ordinary": ("o", Limits(0, 0))}
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "hunt": ("CA31C.Hunt", "chosen"), "ordinary": ("Kics.Runtime", "search")}


def counted(program: object) -> Iterator[str]:
    jobs = [(case, col) for case in CASES for col in SHOWN]

    def one(job: tuple[str, str]) -> dict[str, int]:
        a, (way, limits) = CASES[job[0]], SHOWN[job[1]]
        file = program.path.parent / f"{list(CASES).index(job[0])}-{list(SHOWN).index(job[1])}.tix"
        if (got := program.ask([limits.text(a, way)], file)[0]) != printed(a, limits, way):
            fail(f"{limits.text(a, way)}: the program prints {got[:200]!r}; expected {printed(a, limits, way)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "calls of the search with a solver / choices that the hunt passes / calls of the ordinary search, for the last probed keys or for the status"
    yield "case | the search; its first reply; the hunt with 128 probes | " + " | ".join(SHOWN)
    for case, a in CASES.items():
        whole, unknown = base.reference(a.query, a.fuel), base.pruned(a.query, a.budget, a.fuel).status == "u"
        for col, (way, limits) in SHOWN.items():
            work, h = done[case, col], hunt(a.query, a.path, limits.probes, limits.few)
            if way == "s":
                wrong = work["nodes"] != done[case, "at once"]["nodes"] or work["hunt"] != (h.steps if unknown else 0)
                again = whole.visits if unknown and h.says != "p" else 0
                # A probe that comes to an end asks the search about nothing but that end.
                wrong |= limits.few == 0 and work["ordinary"] != again + (h.failed if unknown else 0)
                wrong |= work["ordinary"] < again
                if wrong:
                    fail(f"{case}, {col}: counted {work}, but the account has {h}, {whole.visits}")
        long = hunt(a.query, a.path, 128, 0)
        yield f"{case} | {whole.status}, {whole.found.count('(')} answers; {'u' if unknown else 'known'}; {long.says} {long.probes} | " + " | ".join(" / ".join(map(str, done[case, col].values())) for col in SHOWN)


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [("startup", ""), *((case, way) for case in CASES for way in SHOWN)]


def job_of(job: tuple[str, str]) -> tuple[str, str]:
    """What is asked, and what must be printed"""
    a, (way, limits) = (CASES[job[0]], SHOWN[job[1]]) if job[1] else (Ask("x", 0, 0, 0, 0, 0), ("o", Limits(0, 0)))
    return limits.text(a, way), printed(a, limits, way) + "\n"


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {job: job_of(job) for job in TIMED}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job in TIMED if turn % 2 else reversed(TIMED):
                sample = wide.timing.run(program, wanted[job][0])
                if sample is None or sample.output != wanted[job][1]:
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
    print(f"ms for a process, the start included: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(SHOWN))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, way]) for way in SHOWN))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca31c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca31c", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca31c" / ".hpc")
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
