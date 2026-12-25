#!/usr/bin/env python3
"""Step I25: runs scripts/i25/measure.lean, and prints medians and ranges.

    scripts/i25/measure.py run RAW [--processes 3] [--timeout 300] [--arms production counted trial] [CASE ...]
    scripts/i25/measure.py show RAW

`run` starts a new process for each case, arm and repetition, and appends its lines to the file RAW as
`case <tab> arm <tab> process <tab> phase <tab> value`. The arms of a case follow each other, and all cases run once
before any runs again. What RAW already has is not run again. A run that reaches the timeout is entered as `timeout`.
Run it on a machine with nothing else to do, after `lake build` and `lake test`.
"""

import argparse
import os
import pathlib
import statistics
import subprocess
import sys
from collections import defaultdict
from typing import NamedTuple

ARMS = ("production", "counted", "trial")
CASES = [
    *(f"share {k}" for k in (2, 4, 6, 8, 10, 12)),
    *(f"right {k}" for k in (8, 16)),
    *(f"full {k}" for k in (4, 5)),
    *(f"call {k}" for k in (8, 10, 12)),
]


class Line(NamedTuple):
    case: str
    arm: str
    process: int
    phase: str
    value: int


def read(path: pathlib.Path) -> list[Line]:
    if not path.exists():
        return []
    lines = []
    for text in path.read_text().splitlines():
        case, arm, process, phase, value = text.split("\t")
        lines.append(Line(case, arm, int(process), phase, int(value)))
    return lines


def run(path: pathlib.Path, cases: list[str], arms: list[str], processes: int, timeout: int) -> None:
    done = {(line.case, line.arm, line.process) for line in read(path)}
    for process in range(processes):
        for case in cases:
            # Another arm goes first each time.
            for arm in arms[process % len(arms) :] + arms[: process % len(arms)]:
                if (case, arm, process) in done:
                    continue
                env = {**os.environ, "I25_CASE": case, "I25_ARM": arm}
                # Not `lake env lean`, which leaves out the options of lakefile.toml.
                command = ["lake", "lean", "scripts/i25/measure.lean"]
                try:
                    result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=timeout, check=False)
                    rows = [line.split(" ") for line in result.stdout.splitlines()]
                    if result.returncode != 0 or not rows or any(len(row) != 2 for row in rows):
                        sys.exit(f"{case}, {arm}: exit {result.returncode}\n{result.stdout}{result.stderr}")
                except subprocess.TimeoutExpired:
                    rows = [["timeout", str(timeout * 10**9)]]
                with path.open("a") as out:
                    out.writelines(f"{case}\t{arm}\t{process}\t{phase}\t{int(value)}\n" for phase, value in rows)
                print(f"{case}, {arm}, process {process}: done", file=sys.stderr, flush=True)


def is_time(phase: str) -> bool:
    return phase in ("command", "timeout") or phase.endswith(".time") or phase.split(".")[0] in ("lift", "meta", "kernel")


def shown(phase: str, values: list[int]) -> str:
    """A time in milliseconds or a memory in MiB, as the median with the least and the greatest; or a count."""
    if is_time(phase) or phase.startswith("memory"):
        unit, scale = ("ms", 1e6) if is_time(phase) else ("MiB", 1024.0)
        low, mid, high = (f"{v / scale:.4g}" for v in (min(values), statistics.median(values), max(values)))
        return f"{mid} ({low}\u2013{high}) {unit}"
    if len(set(values)) != 1:
        sys.exit(f"{phase}: a count that differs between processes: {values}")
    return f"{values[0]:,}"


def show(path: pathlib.Path) -> None:
    table: defaultdict[tuple[str, str], defaultdict[str, list[int]]] = defaultdict(lambda: defaultdict(list))
    for line in read(path):
        table[line.case, line.phase][line.arm].append(line.value)
    current = ""
    for (case, phase), by_arm in table.items():
        if case != current:
            print(f"\n{case}")
            current = case
        print(f"  {phase}: " + "; ".join(f"{arm} {shown(phase, by_arm[arm])}" for arm in ARMS if arm in by_arm))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["run", "show"])
    parser.add_argument("raw", type=pathlib.Path)
    parser.add_argument("cases", nargs="*", default=CASES)
    parser.add_argument("--arms", nargs="+", choices=ARMS, default=list(ARMS))
    parser.add_argument("--processes", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=300)
    args = parser.parse_args()
    if args.action == "run":
        run(args.raw, args.cases or CASES, args.arms, args.processes, args.timeout)
    else:
        show(args.raw)


if __name__ == "__main__":
    main()
