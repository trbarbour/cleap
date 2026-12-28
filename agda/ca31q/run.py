#!/usr/bin/env python3
"""Step CA31Q: one report, a hunt with a given number of probes, and settling from the same report. Compared with settling at once, with
CA31C's client that searches again, with CA31B's and CA29Q's and with the ordinary search. Compiled, compared with an account in Python,
counted and measured (doc/reports/REPORT-CA31Q.md). Run by hand; the study's check covers agda/clients/CA31Q and agda/test/refused/CA31Q only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31q/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31q/run.py record'                the same, but write agda/ca31q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31q/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca31q/run.py table <raw.csv>                                            the summary, from the raw samples

The questions, the accounts of the searches and of the hunt, and the cases that are timed are step CA31C's. How often a function was
entered is GHC's own count (`-fhpc`), and the times are of a build without it. Needs `agda` of the study's pin, works on a copy; run
nothing else while it measures.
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
RECORDED: Final = HERE / "ca31q" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31q: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
before: Final = landed("ca31c")                          # the questions, the hunt and the cases
desk, base, wide = before.desk, before.base, before.wide
Ask, Limits, hunt = before.Ask, before.Limits, before.hunt


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

HUNTS: Final = (Limits(0, 0), Limits(1, 0), Limits(2, 0), Limits(5, 0), Limits(2, 3), Limits(1000, 0))


def printed(a: Ask, limits: Limits, way: str) -> str:
    return "".join(desk.truth(a)) if way in "jt" else before.printed(a, limits, way)


def asked() -> Iterator[tuple[Ask, Limits, str]]:
    """All with way j. The path is the guide of the hunt."""
    for q in before.questions():
        keys = desk.keys_of(*q)
        yield from ((Ask(*q, k, fuel, "", path), limits, "j") for k in desk.BUDGETS for fuel in range(keys + 2) for path in ("", "1"[:keys]) for limits in HUNTS)
    for q in before.SMALL:
        keys = desk.keys_of(*q)
        for digits in ("".join(d) for d in before.product("012", repeat=keys) if any(x != "0" for x in d)):
            yield from ((Ask(*q, 2, fuel, digits), limits, "j") for fuel in range(min(keys, 4) + 1) for limits in (HUNTS[0], HUNTS[2], HUNTS[5]))


def compared(program: object) -> Iterator[str]:
    asks = list(asked())

    def part(n: int) -> list[str]:
        mine = asks[n::desk.PARTS]
        got = program.ask([limits.text(a, way) for a, limits, way in mine], program.path.parent / f"part-{n}.tix")
        return [f"{limits.text(a, way)}: {line!r}, expected {printed(a, limits, way)!r}" for (a, limits, way), line in zip(mine, got, strict=True) if line != printed(a, limits, way)]
    with ThreadPoolExecutor(4) as pool:
        bad = [line for some in pool.map(part, range(desk.PARTS)) for line in some]
    if bad:
        fail(f"{len(bad)} replies differ, the first for {bad[0]}")
    malformed = [line[0] + "j" + line[2:] if line[1:2] == "s" else line for line in before.MALFORMED]
    if answered := [line for line in program.ask(malformed, program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asks)} requests, {sum(not a.fresh for a, *_ in asks)} of them after decisions; {len(malformed)} malformed requests refused"
    yield "What two probes from the usual path do, where the report leaves the status open"
    yield "question | arguments, decisions, budget and fuel | open after the report | a path is found | there is none or the hunt stops: the search ends, it is cut"
    rows: dict[str, Counter[str]] = {}
    for a, limits, _ in asks:
        if limits != HUNTS[2] or a.path:
            continue
        row = rows.setdefault(a.name, Counter())
        row["all"] += 1
        if base.pruned(a.query, a.budget, a.fuel).status == "u":
            row["open"] += 1
            row["p" if hunt(a.query, "", 2, 0).says == "p" else desk.truth(a)[0]] += 1
    for name, row in rows.items():
        yield f"{before.NAMES[name]} | {row['all']} | {row['open']} | {row['p']} | {row['e']}, {row['c']}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = before.CASES
SHOWN: Final = {"at once": ("j", Limits(0, 0)), "1 probe": ("j", Limits(1, 0)), "2 probes": ("j", Limits(2, 0)), "16 probes": ("j", Limits(16, 0)), "128 probes": ("j", Limits(128, 0)),
                "2 probes, searched again": ("s", Limits(2, 0)), "a path tried": ("t", Limits(0, 0)), "CA29Q's client": ("a", Limits(0, 0)), "ordinary": ("o", Limits(0, 0))}
COUNTED: Final = before.COUNTED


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
    yield "calls of the search with a solver / choices that the hunt passes / calls of the ordinary search, one for each probe that fails, and for the status"
    yield "case | the search; its first reply | " + " | ".join(SHOWN)
    for case, a in CASES.items():
        first, whole = base.pruned(a.query, a.budget, a.fuel), base.reference(a.query, a.fuel)
        unknown, at_once = first.status == "u", done[case, "at once"]
        # Settling stops at the first skipped subtree that is cut.
        wrong = at_once["hunt"] != 0 or not (0 < at_once["ordinary"] <= first.second if unknown else at_once["ordinary"] == 0)
        wrong |= unknown and whole.status == "e" and at_once["ordinary"] != first.second
        for col, (way, limits) in SHOWN.items():
            if way == "j":
                work, h = done[case, col], hunt(a.query, a.path, limits.probes, limits.few)
                settled = 0 if h.says == "p" else at_once["ordinary"]
                wrong |= work["nodes"] != at_once["nodes"] or work["hunt"] != (h.steps if unknown else 0) or work["ordinary"] != settled + (h.failed if unknown else 0)
        if wrong:
            fail(f"{case}: counted {({col: done[case, col] for col in SHOWN})}, but the account has {first}, {whole}")
        yield f"{case} | {whole.status}, {whole.found.count('(')} answers; {'u' if unknown else 'known'} | " + " | ".join(" / ".join(map(str, done[case, col].values())) for col in SHOWN)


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
    for part in ("src", "clients", "ca31q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca31q", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca31q" / ".hpc")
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
