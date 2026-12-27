#!/usr/bin/env python3
"""Step M116: the comparison that PROTOCOL.md asks for, from the lines that Runs.lean prints."""

import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from statistics import median


@dataclass(frozen=True)
class Run:
    group: str
    middle: int
    largest: int


def kind(tag: str) -> str:
    return tag.split("-")[0]


def main(path: Path) -> int:
    runs: dict[tuple[str, str], Run] = {}
    stages: dict[str, list[str]] = {}
    grid: Counter[tuple[str, str]] = Counter()
    interrupts: list[list[str]] = []
    for line in path.read_text().splitlines():
        match line.split("\t"):
            case ["run", tag, arm, group, _, middle, largest]:
                runs[tag, arm] = Run(group, int(middle), int(largest))
            case ["stage", tag, *rest]:
                stages[tag] = rest
            case ["grid", tag, _, group]:
                grid[kind(tag), group] += 1
            case ["interrupt", *rest]:
                interrupts.append(rest)
            case _:
                raise SystemExit(f"not a line of the runs: {line}")
    tags = list(stages)
    assert len(tags) == 46 and len(runs) == 3 * len(tags) and sum(grid.values()) == 960 and len(interrupts) == 10

    print("| Request | Command | ms | Harness | ms | Deeper reading | ms |\n| --- | --- | --: | --- | --: | --- | --: |")
    for tag in tags:
        cells = [f"{runs[tag, arm].group} | {runs[tag, arm].middle / 1000:.0f}" for arm in ("command", "harness", "deeper")]
        print(f"| {tag} | {' | '.join(cells)} |")
    for arm in ("command", "harness", "deeper"):
        print(arm, dict(Counter(runs[tag, arm].group for tag in tags)))
        times = [runs[tag, arm].middle for tag in tags]
        print(f"  ms: median {median(times) / 1000:.0f}, largest {max(runs[tag, arm].largest for tag in tags) / 1000:.0f}")
    for group in ("accepted", "reason", "limit"):
        for arm in ("harness", "deeper"):
            ratios = [runs[tag, arm].middle / runs[tag, "command"].middle for tag in tags if runs[tag, "command"].group == group]
            print(f"command says {group}: {arm} / command, {len(ratios)} requests: median {median(ratios):.2f}, from {min(ratios):.2f} to {max(ratios):.2f}")

    print("\nStages alone: answer, ms, thousands of small allocations")
    for tag in tags:
        s = stages[tag]
        print(f"{tag}: " + "; ".join(f"{name} {s[i]} {int(s[i + 1]) / 1000:.0f} {s[i + 2]}" for name, i in (("check", 0), ("reading", 3), ("reason", 6))))
    print("\nGrid:", ", ".join(f"{k} {g} {n}" for (k, g), n in sorted(grid.items())))
    for rest in interrupts:
        print("interrupt", *rest)
    wrong = sum(r.group == "WRONG" for r in runs.values()) + sum(n for (_, g), n in grid.items() if g == "WRONG") + sum(r[2] == "WRONG" for r in interrupts)
    left = sum(r[2] != "interrupted" or r[4] != "0" for r in interrupts)
    unsteady = sum("then" in r.group for r in runs.values())
    # The protocol's threshold: accepted evidence takes under 10% longer than with the command, at the median.
    cost = median(runs[tag, "harness"].middle / runs[tag, "command"].middle for tag in tags if runs[tag, "command"].group == "accepted")
    print(f"\nAccepted evidence, harness / command at the median: {cost:.2f}, {'under' if cost < 1.1 else 'NOT under'} 1.10")
    print(f"Wrong claims: {wrong}. Interruptions that failed or left a constant: {left}. Requests with two answers: {unsteady}")
    return 1 if wrong or left or unsteady or cost >= 1.1 else 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
