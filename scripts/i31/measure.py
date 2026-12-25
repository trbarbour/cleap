#!/usr/bin/env python3
"""Step I31: runs scripts/i31/measure.lean, and prints medians and ranges (after scripts/i26/measure.py).

    scripts/i31/measure.py run RAW [--processes 3] [--timeout 600] [CASE ...]
    scripts/i31/measure.py show RAW

`run` starts a new process for each case and repetition, and appends its lines to the file RAW as
`case <tab> process <tab> kind <tab> phase <tab> value`. What RAW already has is not run again, so an interrupted run
can be continued. A case that fails or takes longer than the timeout stops the run with its output. Run it on a machine
with nothing else to do, after `lake build` and `lake test`.
"""

import argparse
import os
import statistics
import subprocess
import sys
from collections import defaultdict
from typing import Dict, List, NamedTuple, Tuple

CASES: List[str] = (
    [f"dense {k}" for k in (8, 16, 32, 64, 128)]
    + [f"{family} {k}" for family in ("permuted", "sparse", "right") for k in (8, 16, 32, 64)]
)
WARM = 2


class Line(NamedTuple):
    case: str
    process: int
    kind: str
    phase: str
    value: int


def read(path: str) -> List[Line]:
    lines: List[Line] = []
    if os.path.exists(path):
        with open(path) as f:
            for text in f:
                case, process, kind, phase, value = text.rstrip("\n").split("\t")
                lines.append(Line(case, int(process), kind, phase, int(value)))
    return lines


def run(path: str, cases: List[str], processes: int, timeout: int) -> None:
    done = {(line.case, line.process) for line in read(path)}
    # All cases once, then again: a slow minute of the machine touches one process of a case, not all.
    for process in range(processes):
        for case in cases:
            if (case, process) in done:
                continue
            env = dict(os.environ, I31_CASE=case, I31_WARM=str(WARM))
            command = ["lake", "lean", "scripts/i31/measure.lean"]
            try:
                result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=timeout)
            except subprocess.TimeoutExpired:
                sys.exit(f"{case}: more than {timeout} s")
            rows = [line.split(" ") for line in result.stdout.splitlines()]
            if result.returncode != 0 or not rows or any(len(row) != 3 for row in rows):
                sys.exit(f"{case}: exit {result.returncode}\n{result.stdout}{result.stderr}")
            with open(path, "a") as f:
                f.writelines(f"{case}\t{process}\t{kind}\t{phase}\t{int(value)}\n" for kind, phase, value in rows)
            print(f"{case}, process {process}: done", file=sys.stderr, flush=True)


def ms(ns: float) -> str:
    value = ns / 1e6
    return f"{value:.0f}" if value >= 100 else f"{value:.1f}" if value >= 1 else f"{value:.2f}"


def summary(values: List[int]) -> str:
    """The median, and the least and the greatest value."""
    return f"{ms(statistics.median(values))} ({ms(min(values))}–{ms(max(values))})"


def show(path: str) -> None:
    times: Dict[Tuple[str, str, str], List[int]] = defaultdict(list)
    phases: Dict[str, List[str]] = defaultdict(list)
    cases: List[str] = []
    for line in read(path):
        times[line.case, line.phase, line.kind].append(line.value)
        if line.case not in cases:
            cases.append(line.case)
        if line.phase not in phases[line.case]:
            phases[line.case].append(line.phase)
    for case in sorted(cases, key=lambda c: CASES.index(c) if c in CASES else len(CASES)):
        print(f"\n{case}")
        for phase in phases[case]:
            beats = times.get((case, phase, "beats"), [])
            if beats:
                print(f"  {phase}: {statistics.median(beats):.0f} ({min(beats)}–{max(beats)})")
                continue
            sizes = set(times.get((case, phase, "size"), []))
            if sizes:
                if len(sizes) != 1:
                    sys.exit(f"{case}, {phase}: the size differs between processes: {sorted(sizes)}")
                print(f"  {phase}: {sizes.pop()}")
                continue
            cold, warm = times[case, phase, "cold"], times.get((case, phase, "warm"), [])
            text = f"  {phase}: cold {summary(cold)} ms"
            print(text + (f", warm {summary(warm)} ms" if warm else "") + f" [{len(cold)}, {len(warm)} runs]")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["run", "show"])
    parser.add_argument("raw")
    parser.add_argument("cases", nargs="*", default=CASES)
    parser.add_argument("--processes", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    if args.action == "run":
        run(args.raw, args.cases or CASES, args.processes, args.timeout)
    else:
        show(args.raw)


if __name__ == "__main__":
    main()
