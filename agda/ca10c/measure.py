#!/usr/bin/env python3
"""Step CA10C: checks and times the program that agda/ca10c/run.sh has built. See that script for the ways to call it.

A request is `<engine><source><demand> <n> <fuel>`; agda/clients/CA10C/Modes.agda names the letters.
"""
import csv
import os
import re
import resource
import statistics
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple

from counts import FAMILIES, count

SIZES = (0, 1, 100, 300, 600, 900, 1200, 1500)
LIMIT_SECONDS = 120
HEAP = "-M4g"
FAMILY_SIZES = (600, 900, 1200, 1500)        # families whose words share their ends, as the query's do
SEPARATE_SIZES = (100, 300, 600, 900)       # families of separate words, which take much longer
CALIBRATION = ("lgv 900 900", "ugv 900 900")    # the only runs that the prediction may use


class Run(NamedTuple):
    program: str
    request: str
    elapsed: float
    cpu: float
    mutator: float      # CPU of the program apart from the garbage collector
    collector: float
    allocated: int      # bytes, over the whole run
    live: int           # bytes, the most found live at a major collection; few happen in a timed run, see `residency`
    held: int           # bytes, the most that the program's runtime held. The operating system's peak isn't used: it
                        # counts this script too, whose copy the program starts as


def expected(request: str) -> str:
    """What must be printed, by enumeration here."""
    (engine, source, demand), n, fuel = request.split()[0], *map(int, request.split()[1:])
    status = "cut" if engine != "n" and fuel < n else "exhausted"
    answers = list(range(n, n - fuel, -1)) if status == "cut" else list(range(n, -1, -1))
    cells = sum(len(FAMILIES[source](d)) for d in range(n))
    front = f"{cells} " if engine == "i" or (source != "q" and engine in "lzuc") else ""
    if engine == "i":
        return front + "\n"
    if engine == "c":
        return front + " ".join(map(str, count(source, n, fuel))) + f" {status} {len(answers)} {sum(answers)}\n"
    if demand == "f":
        return front + (f"{answers[0]}\n" if answers else "none\n")
    shown = {"t": "", "c": f" {len(answers)}", "v": f" {len(answers)} {sum(answers)}", "r": "".join(f" {a}" for a in answers)}
    return front + status + shown[demand] + "\n"


def run(program: Path, request: str, want: str, *flags: str) -> Run | None:
    """One run, or None if it is stopped by a limit. Any other answer than the expected one ends the measurement."""
    with tempfile.TemporaryDirectory() as directory:
        report = Path(directory) / "rts"
        out = Path(directory) / "out"
        start = time.monotonic()
        with out.open("w") as sink:
            process = subprocess.Popen([program, "+RTS", HEAP, *flags, f"-t{report}", "--machine-readable", "-RTS"],
                                       stdin=subprocess.PIPE, stdout=sink, stderr=subprocess.DEVNULL, text=True,
                                       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (LIMIT_SECONDS, LIMIT_SECONDS)))
            process.stdin.write(request + "\n")
            process.stdin.close()
            _, status, usage = os.wait4(process.pid, 0)
        elapsed = time.monotonic() - start
        if status != 0:
            return None
        if out.read_text() != want:
            sys.exit(f"{program.name}: {request}: {out.read_text()[:200]!r}; expected {want[:200]!r}")
        rts = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', report.read_text()))
        return Run(program.name, request, elapsed, usage.ru_utime + usage.ru_stime, float(rts["mut_cpu_seconds"]),
                   float(rts["GC_cpu_seconds"]), int(rts["allocated_bytes"]), int(rts["max_live_bytes"]), int(rts["max_mem_in_use_bytes"]))


def check(program: Path) -> None:
    """Ordered answers, status and counts, against the enumeration and against counts.py."""
    done = 0
    for n in (0, 1, 2, 3, 7, 40):
        for fuel in sorted({0, 1, n // 2, max(n - 1, 0), n, 2 * n + 1}):
            for engine, sources in (("l", "qgmrphs"), ("z", "qgmrphs"), ("u", "qgmrphs"), ("c", "qgmrphs"), ("e", "q"), ("n", "q"), ("i", "gmrphs")):
                for source in sources:
                    for demand in "v" if engine in "ci" else "tfcvr":
                        request = f"{engine}{source}{demand} {n} {fuel}"
                        if run(program, request, expected(request)) is None:
                            sys.exit(f"{request} doesn't end well")
                        done += 1
    for request in ("cqv 300 300", "cqv 300 150", "chv 300 300", "csv 300 300", "cmv 300 300", "crv 300 300", "lmv 900 900", "lrv 900 900", "lpv 100 50"):
        if run(program, request, expected(request)) is None:
            sys.exit(f"{request} doesn't end well")
        done += 1
    print(f"check: {done} runs printed what was expected")


def sample(work: list[tuple[Path, str]], rounds: int, table: "csv.writer") -> dict[tuple[str, str], list[Run]]:
    """Each round runs everything once, every other round backwards, so that a drift of the machine falls on all alike."""
    samples: dict[tuple[str, str], list[Run]] = defaultdict(list)
    for index in range(rounds):
        for program, request in work if index % 2 == 0 else reversed(work):
            want = expected(request if program.name != "MainSearchPlain" else "lqr " + request[2:])
            result = run(program, request, want)
            if result is None:
                print(f"CENSORED: {program.name}: {request} (limits: {LIMIT_SECONDS} s of CPU, heap {HEAP[2:]})")
                table.writerow([index, program.name, request, "censored"])
                continue
            table.writerow([index, *result])
            samples[program.name, request].append(result)
    return samples


def show(samples: dict[tuple[str, str], list[Run]]) -> None:
    for (program, request), runs in samples.items():
        cpu = [r.cpu for r in runs]
        print(f"{program:15} {request:13} elapsed {statistics.median(r.elapsed for r in runs):7.3f}  cpu {statistics.median(cpu):7.3f}"
              f" ({min(cpu):.3f} to {max(cpu):.3f})  collector {statistics.median(r.collector for r in runs):6.3f}"
              f"  allocated {statistics.median(r.allocated for r in runs) / 1e6:9.1f} MB"
              f"  held {max(r.held for r in runs) / 1e6:6.1f} MB")


def residency(program: Path, requests: list[str]) -> None:
    """The most data live at once, as seen by frequent major collections (step CA11I says why `-F0.01`). One run each, not timed."""
    for request in requests:
        result = run(program, request, expected(request), "-G1", "-A64k", "-F0.01")
        print(f"live {request:13} {'CENSORED' if result is None else f'{result.live / 1e6:7.2f} MB'}")


def median(samples: dict[tuple[str, str], list[Run]], request: str) -> float:
    return statistics.median(r.cpu for r in samples["Main", request])


def predict(first: dict[tuple[str, str], list[Run]]) -> float:
    """Seconds for a call of `sameID`, from one family at one size, less the control without lookups."""
    c = count("g", 900, 900)
    return (median(first, CALIBRATION[0]) - median(first, CALIBRATION[1])) / (c.bits + c.ends)


def later(program: Path, rounds: int, table: "csv.writer") -> None:
    """The first answer, the status and all values, with the runtime's join and with the one that waits."""
    requests = [f"{engine}q{demand} {n} {fuel}" for n, fuel in ((600, 600), (1500, 1500), (1500, 750))
                for demand in "ftv" for engine in "lz"]
    show(sample([(program, r) for r in requests], rounds, table))
    residency(program, requests)


def main() -> None:
    programs = Path(sys.argv[2])
    main_program, plain = programs / "Main", programs / "MainSearchPlain"
    if sys.argv[1] == "check":
        check(main_program)
        return
    rounds, raw = int(sys.argv[3]), Path(sys.argv[4])
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", *Run._fields])
        for program, request in ((main_program, "lqv 900 900"), (plain, "u 900 900")):      # warm-up, not recorded
            run(program, request, expected("lqv 900 900" if program is main_program else "lqr 900 900"))
        if sys.argv[1] == "later":
            later(main_program, rounds, table)
            return

        print("# calibration")
        first = sample([(main_program, r) for r in CALIBRATION], rounds, table)
        show(first)
        call = predict(first)
        print(f"# prediction, before the runs below: {call * 1e9:.2f} ns for a call of sameID")
        predicted = {}
        for source, sizes in (("gmrq", FAMILY_SIZES), ("phs", SEPARATE_SIZES)):
            for n in sizes:
                for s in source:
                    c = count(s, n, n)
                    predicted[s, n] = call * (c.bits + c.ends)
                    print(f"lookups of {s} at {n}: {predicted[s, n]:.3f} s")
        file.flush()

        work = [(main_program, f"lq{demand} {n} {n}") for n in SIZES for demand in "tcvr"]
        work += [(main_program, f"{engine}qv {n} {n}") for n in SIZES for engine in "uen"]
        work += [(main_program, f"lqv {n} {fuel}") for n in (600, 1500) for fuel in (0, n // 2, 2 * n)]
        work += [(main_program, f"{engine}{source}v {n} {n}") for n in FAMILY_SIZES for source in "gmr" for engine in "lui"]
        work += [(main_program, f"{engine}{source}v {n} {n}") for n in SEPARATE_SIZES for source in "phs" for engine in "lui"]
        work += [(plain, f"u {n} {n}") for n in (600, 1500)]
        print("# measurements")
        samples = sample(work, rounds, table)
        show(samples)
        print("# residency")
        residency(main_program, [f"{e}qv {n} {n}" for n in (600, 1500) for e in "luen"]
                  + [f"{e}{s}v 1500 1500" for s in "gmr" for e in "lui"]
                  + [f"{e}{s}v 900 900" for s in "gphs" for e in "lui"] + ["lqv 1500 750", "lqr 1500 1500"])
        print("# lookups: measured (with lookups less without) against predicted")
        for (source, n), seconds in predicted.items():
            measured = median(samples, f"l{source}v {n} {n}") - median(samples, f"u{source}v {n} {n}")
            print(f"{source} {n}: measured {measured:.3f} s, predicted {seconds:.3f} s, ratio {measured / seconds:.2f}")


if __name__ == "__main__":
    main()
