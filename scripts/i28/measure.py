#!/usr/bin/env python3
"""Step I28: runs scripts/i28/measure.lean, and prints the two proofs side by side.

    scripts/i28/measure.py run RAW [--processes 3] [--timeout 900] [CASE ...]
    scripts/i28/measure.py show RAW
    scripts/i28/measure.py library RAW

`run` starts a new process for each case and repetition, and appends its lines to the file RAW as
`process <tab> case <tab> side <tab> what <tab> value`. A case that RAW already has isn't run again. `show` prints a
table of the families, with the medians of the times. `library` prints a summary of the case `library`. Run it on a machine
with nothing else to do, after `lake build` and `lake test`.
"""

import argparse
import os
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from typing import Dict, List, NamedTuple, Optional, Tuple

CASES: List[str] = (
    [f"sites {k}" for k in (4, 8, 16, 32, 64)]
    + [f"calls {k}" for k in (2, 4, 8, 16, 32, 64, 72)]
    + [f"chain {k}" for k in (4, 8, 16, 32)]
)


class Line(NamedTuple):
    process: int
    case: str
    side: str
    what: str
    value: str


def read(path: str) -> List[Line]:
    lines: List[Line] = []
    if os.path.exists(path):
        with open(path) as f:
            for text in f:
                process, case, side, what, value = text.rstrip("\n").split("\t")
                lines.append(Line(int(process), case, side, what, value))
    return lines


def is_family(case: str) -> bool:
    """Whether a case is a family with a size, listed in CASES or not. Any other case is a context of `library`."""
    family, _, size = case.partition(" ")
    return family in ("sites", "calls", "chain") and size.isdigit()


def run(path: str, cases: List[str], processes: int, timeout: int) -> None:
    seen = {(line.case if is_family(line.case) else "library", line.process) for line in read(path)}
    for process in range(processes):
        for case in cases:
            if (case, process) in seen:
                continue
            # `lake lean` applies the options of lakefile.toml; `lake env lean` does not. `-q` leaves out the logs of the imports.
            command = ["lake", "-q", "lean", "scripts/i28/measure.lean"]
            try:
                result = subprocess.run(
                    command, env=dict(os.environ, I28_CASE=case), capture_output=True, text=True, timeout=timeout
                )
            except subprocess.TimeoutExpired:
                sys.exit(f"{case}: more than {timeout} s")
            rows = [line for line in result.stdout.splitlines() if line.count("\t") == 3]
            if result.returncode != 0 or not rows or len(rows) != len(result.stdout.splitlines()):
                sys.exit(f"{case}: exit {result.returncode}\n{result.stdout[-3000:]}{result.stderr[-3000:]}")
            with open(path, "a") as f:
                f.writelines(f"{process}\t{row}\n" for row in rows)
            print(f"{case}, process {process}: done", file=sys.stderr, flush=True)


Key = Tuple[str, str, str]


def collect(lines: List[Line]) -> Dict[Key, List[str]]:
    values: Dict[Key, List[str]] = defaultdict(list)
    for line in lines:
        values[line.case, line.side, line.what].append(line.value)
    return values


def median(values: Dict[Key, List[str]], case: str, side: str, what: str) -> Optional[float]:
    found = values.get((case, side, what))
    return statistics.median(map(int, found)) if found else None


def cell(value: Optional[float], unit: float, digits: int) -> str:
    return "-" if value is None else f"{value / unit:.{digits}f}"


# What a table shows: heading, name in the raw file, unit, digits.
COLUMNS: List[Tuple[str, str, float, int]] = [
    ("construct ms", "construct.ns", 1e6, 0),
    ("register ms", "register.ns", 1e6, 0),
    ("kernel ms", "kernel.ns", 1e6, 0),
    ("all ms", "all.ns", 1e6, 0),
    ("heartbeats", "all.heartbeats", 1e3, 0),
    ("proof tree", "proof.tree", 1, 0),
    ("distinct", "proof.distinct", 1, 0),
    ("other constants", "other.constants", 1, 0),
]


def show(path: str) -> None:
    lines = [line for line in read(path) if is_family(line.case)]
    values = collect(lines)
    others = sorted({line.case for line in lines} - set(CASES))
    print("| case | proof | outcome | " + " | ".join(c[0] for c in COLUMNS) + " |")
    print("| --- " * (3 + len(COLUMNS)) + "|")
    for case in CASES + others:
        for side in ("old", "trial"):
            outcomes = sorted(set(values.get((case, side, "outcome"), [])))
            if outcomes:
                cells = [cell(median(values, case, side, what), unit, digits) for _, what, unit, digits in COLUMNS]
                print(f"| {case} | {side} | {', '.join(outcomes)} | " + " | ".join(cells) + " |")


def library(path: str) -> None:
    lines = [line for line in read(path) if not is_family(line.case) and line.process == 0]
    values = collect(lines)
    cases = sorted({line.case for line in lines})
    without = [c for c in cases if (c, "both", "outcome") in values]
    print(f"{len(cases)} contexts; {len(without)} aren't a table read at the reversed path: {', '.join(without)}")
    had = [c for c in cases if c not in without and (c, "both", "new") not in values]
    print(f"{len(had)} have a theorem `q.natOnly`")
    same = [values.get((c, "old", "same.as.registered"), ["-"])[0] for c in had]
    print(f"the copy's proof is the registered one: {dict(Counter(same))}")
    pairs: Dict[Tuple[str, str], List[str]] = defaultdict(list)
    for c in cases:
        if c not in without:
            old, new = (values[c, side, "outcome"][0] for side in ("old", "trial"))
            pairs[old, new.split(":")[0]].append(c)
    for (old, new), which in sorted(pairs.items()):
        print(f"old {old}, trial {new}: {len(which)}" + (f": {', '.join(which)}" if len(which) <= 12 else ""))
    both = [c for c in pairs["proved", "proved"]]
    for title, group in (
        ("with a theorem", [c for c in both if c in set(had)]),
        ("without", [c for c in both if c not in set(had)]),
    ):
        print(f"\nBoth proved, {title}: {len(group)}; sums")
        for heading, what, unit, digits in COLUMNS:
            sums = [sum(int(values[c, side, what][0]) for c in group) for side in ("old", "trial")]
            print(f"  {heading}: old {sums[0] / unit:.{digits}f}, trial {sums[1] / unit:.{digits}f}")
        worse = [c for c in group if int(values[c, "trial", "all.ns"][0]) > int(values[c, "old", "all.ns"][0])]
        print(f"  slower in the trial: {len(worse)}")
        larger = [c for c in group if int(values[c, "trial", "proof.tree"][0]) > int(values[c, "old", "proof.tree"][0])]
        print(f"  larger in the trial: {len(larger)} {larger[:5]}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["run", "show", "library"])
    parser.add_argument("raw")
    parser.add_argument("cases", nargs="*")
    parser.add_argument("--processes", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    if args.action == "run":
        run(args.raw, args.cases or CASES, args.processes, args.timeout)
    elif args.action == "show":
        show(args.raw)
    else:
        library(args.raw)


if __name__ == "__main__":
    main()
