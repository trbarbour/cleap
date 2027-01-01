#!/usr/bin/env python3
"""Step M216: the report's tables and PROTOCOL.md's expectations, from parts.txt and editor.json: tables.py DIR"""
import json
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median
from typing import Any, Final

PARTS: Final = ("parsing", "evidence, without notes", "evidence, with notes", "check", "statement and message", "findReferences", "findReferences, shared", "findModuleRefs")
COUNTS: Final = ("characters, a count", "notes, a count", "names, a count")
Parts = dict[tuple[str, str, str], dict[int, int]]


def read(path: Path) -> Parts:
    parts: Parts = defaultdict(dict)
    for line in path.read_text(encoding="utf-8").splitlines():
        name, layout, what, run, number = line.split("\t")
        assert int(run) not in parts[name, layout, what], line
        parts[name, layout, what][int(run)] = int(number)
    return parts


def middle(parts: Parts, name: str, layout: str, what: str) -> float:
    return median(us for run, us in parts[name, layout, what].items() if run > 0) / 1000


def show(parts: Parts) -> None:
    names = list(dict.fromkeys(name for name, _, _ in parts))
    layouts = list(dict.fromkeys(layout for _, layout, _ in parts))
    print("| Request | Layout | Characters | Notes | Names | " + " | ".join(PARTS) + " |\n|" + " --- |" * 2 + " ---: |" * (3 + len(PARTS)))
    for name in names:
        for layout in layouts:
            counts = [f"{parts[name, layout, c][0]:,}" for c in COUNTS]
            print(f"| {name} | {layout} | {' | '.join(counts)} | {' | '.join(f'{middle(parts, name, layout, p):,.0f}' for p in PARTS)} |")
    print("\nMilliseconds, medians. First rounds of `findModuleRefs`, one line and lines:")
    for name in names:
        a, b = (parts[name, layout, "findModuleRefs"][0] / 1000 for layout in ("one", "lines"))
        print(f"- {name}: {a:,.0f} and {b:,.0f}")


def editor(found: dict[str, dict[str, Any]]) -> None:
    keys = list(next(iter(found.values()))["check ms after an edit"])
    for title, what in (("From an edit to the end of the check", "check ms after an edit"), ("First hover after an edit", "first hover ms after an edit")):
        print(f"\n{title}, medians in ms, and the first edit in brackets:\n\n| Request | " + " | ".join(keys) + " |\n| --- |" + " ---: |" * len(keys))
        for name, r in found.items():
            print(f"| {name} | " + " | ".join(f"{median(r[what][k]):,.0f} ({r[what][k][0]:,})" for k in keys) + " |")
    print("\nThe same as `now` on one line, of all places asked, or of the constructors for uses:\n\n| Request | What | " + " | ".join(keys) + " |\n| --- | --- |" + " ---: |" * len(keys))
    for name, r in found.items():
        for what in ("the same hover and range", "the same definition", "the same uses"):
            total = r["places"] if what != "the same uses" else len(next(iter(r["uses"].values())))
            print(f"| {name} | {what} | " + " | ".join(f"{r[what][k]} of {total}" for k in keys) + " |")
    answers = "right, wrong, right, wrong then right, right then wrong"
    print("\nThe same answers to five edits in all six files, and refused exactly where it has to be:")
    for name, r in found.items():
        every = list(r[answers].values())
        refused = [["refused" in " ".join(said) for said in a] for a in every]
        print(f"- {name}: {'yes' if all(a == every[0] for a in every) and all(x == [False, True, False, False, True] for x in refused) else 'NO'}")
    print("\nMemory of the file's process, MB:")
    for name, r in found.items():
        print(f"- {name}: " + ", ".join(f"{k} {v}" for k, v in r["memory MB"].items()))


if __name__ == "__main__":
    here = Path(sys.argv[1])
    if (here / "parts.txt").exists():
        show(read(here / "parts.txt"))
    if (here / "editor.json").exists():
        editor(json.loads((here / "editor.json").read_text(encoding="utf-8")))
