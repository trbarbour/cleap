#!/usr/bin/env python3
"""Step CA31B: CA30Q's indexed client, which settles an unknown status from its own report, against the same client with a new search, against
CA29Q's client and the ordinary search. Compiled, compared with an account in Python, counted and measured (doc/reports/REPORT-CA31B.md).
Run by hand; the study's check covers agda/clients/CA31B and agda/test/refused/CA31B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31b/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31b/run.py record'                the same, but write agda/ca31b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca31b/run.py table <raw.csv>                                            the summary, from the raw samples

The questions and the account of the searches are step CA30Q's. How often a function was entered is GHC's own count (`-fhpc`), and the
times are of a build without it. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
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
RECORDED: Final = HERE / "ca31b" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31b: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
desk: Final = landed("ca30q")
base, wide = desk.base, desk.wide
Ask = desk.Ask


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def expected(a: Ask) -> str:
    return "".join(desk.truth(a))


def malformed() -> list[str]:
    return [line[0] + "s" + line[2:] if len(line) > 1 and line[1] in "ca" else line for line in desk.MALFORMED]


def compared(program: object) -> Iterator[str]:
    asks = desk.asks()

    def part(n: int) -> list[str]:
        mine = asks[n::desk.PARTS]
        got = program.ask([a.text("s") for a in mine], program.path.parent / f"part-{n}.tix")
        return [f"{a.text('s')}: {line!r}, expected {expected(a)!r}" for a, line in zip(mine, got, strict=True) if line != expected(a)]
    with ThreadPoolExecutor(4) as pool:
        bad = [line for some in pool.map(part, range(desk.PARTS)) for line in some]
    if bad:
        fail(f"{len(bad)} replies differ, the first for {bad[0]}")
    if answered := [line for line in program.ask(malformed(), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asks)} requests, {sum(not a.fresh for a in asks)} of them after decisions; {len(malformed())} malformed requests refused"
    yield "question | arguments, decisions, paths, budget and fuel | settled by a second search: it ends, it is cut | nodes: the first search, the skipped, the ordinary search"
    rows: dict[str, Counter[str]] = {}
    for a in asks:
        row = rows.setdefault(a.name, Counter())
        row["all"] += 1
        if desk.first_known(a, "i") != "u":
            continue
        first, whole = base.pruned(a.query, a.budget, a.fuel), base.reference(a.query, a.fuel)
        # With the decisions taken into the query, the nodes of their keys are gone.
        if first.visits + first.second > whole.visits or (a.fresh and first.visits + first.second != whole.visits):
            fail(f"{a}: {first}, {whole}")
        row.update({whole.status: 1, "first": first.visits, "skipped": first.second, "ordinary": whole.visits})
    for name, row in rows.items():
        yield f"{desk.NAMES[name]} | {row['all']} | {row['e']}, {row['c']} | {row['first']}, {row['skipped']}, {row['ordinary']}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "dependent, no answers, ends": Ask("b", 999, 20, 10, 8, 32),
    "dependent, no answers, cut": Ask("b", 999, 20, 10, 8, 16),
    "dependent, 62 answers, ends": Ask("b", 40, 20, 10, 8, 32),
    "dependent, 28 answers, ends": Ask("b", 20, 20, 10, 8, 32),
    "dependent, 62 answers, cut": Ask("b", 40, 20, 10, 8, 28),
    "dependent, long, cut": Ask("b", 999, 1, 150, 8, 100),
    "the same, with a good path": Ask("b", 999, 1, 150, 8, 100, "", "1"),
    "computed, up to 120, path good": Ask("d", 999, 120, 0, 8, 60),
    "computed, up to 120, path refused": Ask("d", 999, 120, 0, 8, 60, "", "1"),
    "computed, 30 decided, path refused": Ask("d", 999, 120, 0, 8, 60, "2" * 30, "0" * 30 + "1"),
    "a chain, cut": Ask("c", 999, 120, 60, 8, 60)}
SHOWN: Final = "Isiao"
TITLES: Final = {"I": "first reply", "s": "settled from the report", "i": "searched again", "a": "CA29Q's client", "o": "ordinary"}
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "path": ("CA30C.Once", "along"), "ordinary": ("Kics.Runtime", "search")}


def printed(a: Ask, way: str) -> str:
    return expected(a) if way == "s" else desk.printed(a, way)


def counted(program: object) -> Iterator[str]:
    jobs = [(case, way) for case in CASES for way in SHOWN]

    def one(job: tuple[str, str]) -> dict[str, int]:
        a, way = CASES[job[0]], job[1]
        file = program.path.parent / f"{list(CASES).index(job[0])}{way}.tix"
        if (got := program.ask([a.text(way)], file)[0]) != printed(a, way):
            fail(f"{a.text(way)}: the program prints {got[:200]!r}; expected {printed(a, way)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "calls of the search with a solver / constructors read on the path / calls of the ordinary search"
    yield "case | the search; after the first reply | " + " | ".join(TITLES[w] for w in SHOWN)
    for case, a in CASES.items():
        first, whole, unknown = base.pruned(a.query, a.budget, a.fuel), base.reference(a.query, a.fuel), desk.first_known(a, "i") == "u"
        work = {way: done[case, way] for way in SHOWN}
        wrong = any(work[way]["nodes"] != work["I"]["nodes"] or work[way]["path"] != work["I"]["path"] for way in "si") or work["I"]["ordinary"] != 0
        wrong |= not unknown and work["s"]["ordinary"] != 0
        # The second search stops at the first skipped subtree that is cut.
        wrong |= unknown and not 0 < work["s"]["ordinary"] <= first.second
        wrong |= unknown and whole.status == "e" and work["s"]["ordinary"] != first.second
        wrong |= a.fresh and (work["o"]["ordinary"] != whole.visits or (unknown and work["i"]["ordinary"] != whole.visits))
        if wrong:
            fail(f"{case}: counted {work}, but the account has {first}, {whole}")
        yield f"{case} | {whole.status}, {whole.found.count('(')} answers; {'u' if unknown else 'known'} | " + " | ".join(" / ".join(map(str, work[way].values())) for way in SHOWN)


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [("startup", ""), *((case, way) for case in CASES for way in SHOWN)]


def job_of(job: tuple[str, str]) -> tuple[str, str]:
    """What is asked, and what must be printed"""
    a, way = (CASES[job[0]], job[1]) if job[1] else (Ask("x", 0, 0, 0, 0, 0), "o")
    return a.text(way), printed(a, way) + "\n"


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
    print(f"ms for a process, the start included: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(TITLES[w] for w in SHOWN))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, way]) for way in SHOWN))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca31b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca31b", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca31b" / ".hpc")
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
