#!/usr/bin/env python3
"""Step M207: the tables and the claims of PROTOCOL.md, from the files that run.sh writes: tables.py DIR"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from statistics import median
from typing import Any

KINDS = {"lines": 1, "chain": 1, "rows": 1, "sum": 1, "width": 1, "file": 0}


def read(path: Path) -> list[list[str]]:
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    assert rows, f"{path} is empty"
    return rows


def depths(out: Path) -> list[str]:
    wrong: list[str] = []
    for kind, generated in KINDS.items():
        print(f"\n{kind}: levels for the check before, the new one, and that with the deepest trees")
        found: dict[str, dict[str, int]] = {}
        for name, _, way, depth, _ in read(out / f"depth-{kind}.txt"):
            found.setdefault(name, {})[way] = int(depth)
        for name, ways in found.items():
            assert len(ways) == (6 if generated else 3), f"{name} isn't finished"
            trees = {int(way.removeprefix("trees of ")): d for way, d in ways.items() if way.startswith("trees")}
            print(f"  {name:12} {ways['before']:5} {ways['one']:5} {trees[max(trees)]:5}")
            if trees[max(trees)] - ways['one'] > 8:
                wrong.append(f"1: {name}")
            if generated and (ways["one"] > 512) != (name == "sum 1021"):
                wrong.append(f"2: {name}")
            if not generated and ways["one"] >= 128:
                wrong.append(f"3: {name}")
    return wrong


def after(out: Path) -> list[str]:
    wrong: list[str] = []
    least: dict[str, dict[str, int]] = {}
    count: dict[tuple[str, str, str], list[int]] = {}
    for name, what, way, answer, *ms in read(out / "after.txt"):
        if what == "least limit":
            least.setdefault(name, {})[way] = int(answer)
            continue
        count.setdefault((what, way, answer), []).append(int(ms[0]))
        right = {"enough": ["accepted"], "interrupted half way": ["interrupted"], "half": ["stopped at the heartbeat limit"], "wrong": ["refused"],
                 "half, interrupted late": ["interrupted", "stopped at the heartbeat limit"]}[what]
        if answer not in right:
            wrong.append(f"4: {name}, {what}, {way}: {answer}")
    print("\nleast limit in thousands of heartbeats, for the new check and the one before")
    for name, ways in least.items():
        print(f"  {name:14} {ways['one']:5} {ways['before']:5} {ways['before'] / ways['one']:5.2f}")
        if ways["before"] <= ways["one"]:
            wrong.append(f"5: {name}")
    print("  within Lean's 200: " + ", ".join(f"{way} {sum(w[way] <= 200 for w in least.values())} of {len(least)}" for way in ("one", "before")))
    print("\nanswers, and all milliseconds")
    for key, times in sorted(count.items()):
        print(f"  {', '.join(key):70} {len(times):3} {sum(times):6}")
    return wrong


def editor(out: Path) -> list[str]:
    wrong: list[str] = []
    found: dict[str, dict[str, Any]] = json.loads((out / "editor.json").read_text())
    print("\nan editor: places, hover ms before and now, s after an edit before, now and without information, MB before and now")
    for name, x in found.items():
        hover, edit, memory = x["hover ms, median"], {way: median(ms) / 1000 for way, ms in x["check ms after an edit"].items()}, x["memory MB"]
        print(f"  {name:11} {x['places']:4} {hover['before']:6} {hover['now']:6} {edit['before']:6.2f} {edit['now']:6.2f} {edit['blind']:6.2f} {memory['before']:4} {memory['now']:4}")
        same = x["the same hover"] == x["the same definition"] == x["places"] and x["said"]["before"] == x["said"]["now"] and all(u["in the text"] == u["before"] == u["now"] for u in x["uses"].values())
        if not same or x["a control without information: the same hover"]:
            wrong.append(f"6: {name}")
        if edit["now"] >= edit["before"]:
            wrong.append(f"7: {name}")
    return wrong


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    broken = depths(folder) + after(folder) + editor(folder)
    print("\n" + ("\n".join("broken, claim " + w for w in broken) or "claims 1 to 7 hold"))
    sys.exit(bool(broken))
