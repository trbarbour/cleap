#!/usr/bin/env python3
"""Step M19: the medians of the repeats of `run.sh`, as a table. `summary.py FILE...`. Milliseconds, then the nodes of the proof."""
import statistics
import sys
from pathlib import Path

rows: dict[tuple[str, str], list[list[str]]] = {}
for path in sys.argv[1:]:
    for line in Path(path).read_text().splitlines():
        mark, case, what, *numbers = line.split("\t")
        if mark != "time" or len(numbers) != 6:
            sys.exit(f"{path}: not a line of the measurement: {line}")
        rows.setdefault((case, what), []).append(numbers)


def median(values: list[str]) -> str:
    if "-" in values:
        return "–"
    ms = statistics.median(map(int, values)) / 1000
    return "0" if ms == 0 else f"{ms:,.3f}" if ms < 0.1 else f"{ms:,.1f}"


print("| Request | Statement | Meta reads | Finder | Before the kernel | Kernel | Nodes, no sharing | Nodes, shared |")
print("| --- | --- | --- | --- | --- | --- | --- | --- |")
for (case, what), runs in rows.items():
    if len(runs) != len(sys.argv) - 1 or len({tuple(r[4:]) for r in runs}) != 1:
        sys.exit(f"{case}, {what}: the repeats differ")
    print("| " + " | ".join([case, what, *(median([r[i] for r in runs]) for i in range(4)), *runs[0][4:]]) + " |")
