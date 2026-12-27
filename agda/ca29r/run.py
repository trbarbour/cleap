#!/usr/bin/env python3
"""Step CA29R: the first solver budget that loses a status, searched from the small budgets on, compiled, compared, counted and measured
(doc/reports/REPORT-CA29R.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29r/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29r/run.py record'                the same, but write agda/ca29r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29r/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, and the live memory
    python3 agda/ca29r/run.py table <raw.csv>                                            the summary, from the raw samples

What is known at each budget, and the two limits, are step CA28B's account, which asks for every budget. The budgets that are tried are worked
out here from the first loss alone. How often a function was entered is GHC's own count (`-fhpc`). The times are of a build without it.
Everything runs on a copy.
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
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29r" / "recorded.txt"
MALFORMED: Final = ("waad 1 1 1 1", "waae 1 1 1 1 1 1", "xaad 1 1 1 1 1", "wxat 1 1 1 1 1", "waxe 1 1 1 1 1", "waaz 1 1 1 1 1", "waa", "waad")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29r: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
before: Final = landed("ca28b")                          # the account of every budget, the limits, and the queries
wide: Final = before.wide                                # GHC's counters and the clock
Query = before.Query
Seen = before.Seen


# ---------------------------------------------------------------------------------------------------------------------
# The budgets that are tried

def tried(first: int | None, limit: int) -> list[int]:
    """1, 2, 4 and so on, and the limit in the end, up to the first that is lost. Then the middle of what is left, counted from the last one
    that is known as if the distance were a power of two. What isn't below the lost end is left out."""
    if limit == 0:
        return []
    climb = [2 ** n for n in range(limit.bit_length()) if 2 ** n < limit] + [limit]
    if first is None:
        return climb
    high = next(k for k in climb if first <= k)
    climb = climb[:climb.index(high) + 1]
    low = climb[-2] if len(climb) > 1 else 0
    step = 2 ** (high - low - 1).bit_length()
    while (step := step // 2) >= 1:
        if low + step < high:
            climb.append(low + step)
        if low + step < first:
            low += step
    return climb


def checked(first: int | None, limit: int) -> list[int]:
    budgets = tried(first, limit)
    most = limit.bit_length() + 1 if first is None else max(1, 2 * (first - 1).bit_length())
    if len(set(budgets)) != len(budgets) or len(budgets) > most or any(not 1 <= k <= limit or first is not None and k >= 2 * first for k in budgets):
        fail(f"a loss at {first} with the limit {limit}: {budgets}")
    return budgets


def printed(x: Seen, demand: str) -> str:
    match demand:
        case "d" | "e":
            return x.printed("o")
        case "t":
            return " ".join(("tried", *map(str, checked(x.first, x.quick))))
    return x.printed(demand)


def grid() -> list[Query]:
    """Step CA28B's queries, where a loss is at most at 3, and some with later ones"""
    return before.grid() + [Query(name, 1, u, b, 0, fuel) for name in "ltuh" for u in (5, 8, 9, 13, 17, 24) for b in (1, 2) for fuel in (1, 3, 6)]


DEMANDS: Final = "ohxdet"
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def compared(program: wide.counting.Program) -> Iterator[str]:
    asked = grid()
    accounts = [before.seen(q) for q in asked]
    pairs = [(q.text(which[0], which[1], demand), printed(x, demand)) for q, account in zip(asked, accounts, strict=True) for which, x in account.items() for demand in DEMANDS]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        answers = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for part, lines in zip(parts, answers, strict=True):
        for (request, want), got in zip(part, lines, strict=True):
            if got != want:
                fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "the solver's keys | evidence | never lost | first lost at 1 | at 2 | at 3 or 4 | at 5 to 8 | later | lower limit is 0"
    for which in accounts[0]:
        some = [account[which] for account in accounts]
        groups = Counter(None if x.first is None else (x.first - 1).bit_length() for x in some)
        yield " | ".join((before.LISTS[which[0]][0], before.EVIDENCE[which[1]], *(str(groups[n]) for n in (None, 0, 1, 2, 3)), str(sum(count for n, count in groups.items() if n is not None and n > 3)), str(sum(x.longest == 0 for x in some))))


# ---------------------------------------------------------------------------------------------------------------------
# What is computed. The evidence is that of all draws, as in CA19F's client.

CASES: Final = {"early: large, lost at once": Query("w", 40, 20, 40, 20, 59), "early: 100 choices, more fuel": Query("l", 1, 100, 2, 0, 40), "late: 100 choices": Query("l", 1, 100, 2, 0, 1),
                "absent: large": Query("w", 20, 10, 20, 10, 41), "absent: repeated keys": Query("d", 43, 0, 20, 0, 20), "at the limit": Query("a", 2, 0, 0, 2, 1),
                "nothing announced": Query("d", 43, 0, 20, 0, 0)}
WAYS: Final = {"o": "one by one", "h": "halving", "d": "from below", "x": "halving, longest announcement", "e": "from below, longest announcement"}
COUNTED: Final = {"budgets": ("CA20F.Use", "report'45'with"), "nodes": ("CA15E.Prune", "prune"), "keys": ("CA28B.Use", "keys")}
Place = tuple[str, str, str]                             # the case, the solver's keys and the way
PLACES: Final[list[Place]] = [(case, keys, way) for case in CASES for keys in before.LISTS for way in WAYS]


def accounted() -> dict[tuple[str, str], Seen]:
    return {(case, keys): before.seen(q, keys)[keys + "a"] for case, q in CASES.items() for keys in before.LISTS}


def budgets(way: str, x: Seen) -> int:
    match way:
        case "d":
            return len(checked(x.first, x.quick))
        case "e":
            return len(checked(x.first, x.longest))
        case "x" if x.longest == 0:
            return 1
    return before.budgets(way, x)


def counted(program: wide.counting.Program) -> Iterator[str]:
    accounts = accounted()

    def work(place: Place) -> dict[str, int]:
        case, keys, way = place
        file = program.path.parent / f"{PLACES.index(place)}.tix"
        if (got := program.ask([CASES[case].text(keys, "a", way)], file)) != [printed(accounts[case, keys], way)]:
            fail(f"{place}: the program prints {got}")
        return {what: wide.entered(program, file.read_text(), *where) for what, where in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:
        done = dict(zip(PLACES, pool.map(work, PLACES), strict=True))
    yield "budgets that are tried / calls of the pruned search"
    yield "query | the solver's keys | first lost | longest announcement | limit from the heights | " + " | ".join(WAYS.values())
    for (case, keys), x in accounts.items():
        for way in WAYS:
            if (got := done[case, keys, way]["budgets"]) != budgets(way, x) or done[case, keys, way]["keys"] > 1:
                fail(f"{case}, {keys}, {way}: {done[case, keys, way]}, expected {budgets(way, x)} budgets")
        yield " | ".join((case, before.LISTS[keys][0], x.printed("o"), str(x.longest), str(x.quick), *(f"{done[case, keys, way]['budgets']} / {done[case, keys, way]['nodes']}" for way in WAYS)))


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

def sampled(program: Path, accounts: dict[tuple[str, str], Seen], place: Place, options: tuple[str, ...] = ()) -> wide.timing.Sample:
    case, keys, way = place
    sample = wide.timing.run(program, CASES[case].text(keys, "a", way), options)
    if sample is None or sample.output != printed(accounts[case, keys], way) + "\n":
        fail(f"{place}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
    return sample


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = accounted()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "keys", "way", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for place in PLACES if turn % 2 else reversed(PLACES):
                sample = sampled(program, accounts, place)
                if turn:
                    table.writerow([turn, *place, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", ""])
        for place in PLACES:                             # memory is looked at after each 64 kB, so this isn't timed
            table.writerow(["live", *place, "", "", "", f"{sampled(program, accounts, place, ('-G1', '-A64k', '-F0.01')).live:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(PLACES)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[Place, list[dict[str, str]]] = {}
    held: dict[Place, float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["keys"], row["way"])
            if row["round"] == "live":
                held[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)

    def cell(place: Place) -> str:
        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {held[place]:.2f}"
    print("the start of the program is in each time; `nothing announced` shows it\nms: median (range); allocated MB; largest live MB")
    print("query | the solver's keys | " + " | ".join(WAYS.values()))
    for case in CASES:
        for keys in before.LISTS:
            print(f"{case} | {before.LISTS[keys][0]} | " + " | ".join(cell((case, keys, way)) for way in WAYS))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca29r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca29r", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca29r" / ".hpc")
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
