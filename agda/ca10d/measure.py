"""Costs of the list and the trie (doc/reports/REPORT-CA10D.md, section 5). Called by run.sh:

    measure.py <program> <samples>

Every request goes to both stores in each round, and the store that goes first alternates. One round before the first
isn't counted. Answers are validated first, for every request: status and answers in order must be equal byte for byte.
What the timed runs print must be equal too. Time and processor time are the whole process's; allocation, peak live
memory and collector time are GHC's own report (`+RTS -t`). Peak live memory is what the collector saw at its major
collections. A run is stopped at LIMIT seconds or HEAP of heap, and then listed as stopped.
"""
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import NamedTuple

LIMIT, HEAP = 60, "4g"
UP_TO = [0, 1, 100, 300, 600, 900, 1200, 1500]
FORCED = ([f"u {n} 0 {n}" for n in UP_TO] + ["u 600 0 0", "u 600 0 300", "u 600 0 1200"]
          + [f"s {d} {b} {d}" for d, b in ((1, 100000), (2, 50000), (4, 20000), (8, 1000))]
          + ["b 14 0 14", "b 17 0 17", "b 14 1000 14", "b 3 100000 3", "r 300 3000 300", "r 3 100000 3"])
FULL = ["u 600 0 600", "u 1500 0 1500", "b 14 0 14"]


class Run(NamedTuple):
    seconds: float
    cpu: float
    allocated: float   # MB
    live: float        # MB
    collector: float   # seconds
    printed: str


def run(program: str, request: str) -> Run | None:
    with tempfile.TemporaryDirectory() as name:
        report = Path(name) / "rts"
        before, start = os.times(), time.monotonic()
        try:
            done = subprocess.run([program, "+RTS", f"-t{report}", "--machine-readable", f"-M{HEAP}", "-RTS"],
                                  input=request + "\n", capture_output=True, text=True, timeout=LIMIT)
        except subprocess.TimeoutExpired:
            return None
        seconds, after = time.monotonic() - start, os.times()
        if done.returncode == 251:      # GHC's code for an exhausted heap
            return None
        if done.returncode != 0 or done.stdout == "not a request\n":
            sys.exit(f"'{request}' failed: {done.stdout}{done.stderr}")
        said = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', report.read_text()))
        cpu = after.children_user + after.children_system - before.children_user - before.children_system
        return Run(seconds, cpu, int(said["bytes allocated"]) / 1e6, int(said["max_bytes_used"]) / 1e6,
                   float(said["GC_cpu_seconds"]), done.stdout)


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.3f} ({min(values):.3f}-{max(values):.3f})"


def main() -> None:
    program, samples = sys.argv[1], int(sys.argv[2])
    if samples < 1:
        sys.exit("at least one sample")
    requests = [f"f {r}" for r in FORCED] + [f"a {r}" for r in FULL]
    validated = 0
    for r in FORCED:
        one, two = run(program, f"l a {r}"), run(program, f"t a {r}")
        if one is None or two is None:
            print(f"not validated, stopped: {r}")
        elif one.printed != two.printed:
            sys.exit(f"the stores differ on '{r}'")
        else:
            validated += 1
    print(f"validated: equal status and equal answers in order on {validated} of {len(FORCED)} requests", flush=True)
    outputs: dict[str, str] = {}
    runs: dict[tuple[str, str], list[Run | None]] = {(s, r): [] for r in requests for s in "lt"}
    for turn in range(samples + 1):
        for r in requests:
            for store in ("lt" if turn % 2 else "tl"):
                sample = run(program, f"{store} {r}")
                if sample is not None and outputs.setdefault(r, sample.printed) != sample.printed:
                    sys.exit(f"two runs of '{r}' differ")
                if turn > 0:
                    runs[store, r].append(sample)
    print("request | store | elapsed s: median (range) | cpu s: median (range) | collector s | allocated MB | peak live MB")
    for r in requests:
        for store in "lt":
            got = [x for x in runs[store, r] if x is not None]
            if len(got) < samples:
                print(f"{r} | {store} | stopped in {samples - len(got)} of {samples}")
                continue
            print(f"{r} | {store} | {spread([x.seconds for x in got])} | {spread([x.cpu for x in got])}"
                  f" | {statistics.median(x.collector for x in got):.3f} | {statistics.median(x.allocated for x in got):.1f}"
                  f" | {statistics.median(x.live for x in got):.2f}")


main()
