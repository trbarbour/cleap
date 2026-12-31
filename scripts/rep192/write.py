#!/usr/bin/env python3
"""Step REP192: puts the certificates of search.rs (stdin) into Cleap/Tests/REP192Search.lean. A line has 40 demands, 11 bits each."""
import re, sys
from pathlib import Path

PATH = Path("Cleap/Tests/REP192Search.lean")

def definition(name: str, demands: list[int]) -> str:
    numbers = [sum(d << (11 * i) for i, d in enumerate(demands[j:j + 20])) for j in range(0, len(demands), 20)]
    lines = [", ".join(f"0x{n:x}" for n in numbers[j:j + 2]) for j in range(0, len(numbers), 2)]
    return f"/-- {len(demands):,} steps. -/\ndef c{name} : List Nat := [\n  " + ",\n  ".join(lines) + "]\n"

found = {}
for line in sys.stdin:
    pair, answer = line.split(":")
    if "table" not in answer:
        found[pair.split()[1]] = [int(d) for d in answer.split()]
text = PATH.read_text()
start, end = "/-! ## The certificates -/\n\n", "/-! ## They are right -/\n"
head, rest = text.split(start)
PATH.write_text(head + start + "\n".join(definition(q, found[q]) for q in sorted(found)) + "\n" + end + rest.split(end)[1])
