#!/usr/bin/env python3
"""Step M224: the tables of the report and PROTOCOL.md's verdicts, from what run.sh wrote: tables.py DIR

A record is: way, round, request, layout, fault, stage, microseconds, or `said` and the words."""
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median
from typing import Final

Case = tuple[str, str, str]
"""Request, layout and fault."""
Times = dict[Case, dict[str, dict[int, dict[str, float]]]]
"""Case, stage, round, way: milliseconds."""
Words = dict[Case, dict[str, set[str]]]
WAYS: Final = ("now", "again", "quick")
STAGES: Final = ("syntax", "request", "evidence", "check", "reason", "words", "theorem_", "end", "display")


def read(path: Path) -> tuple[Times, Words]:
    times: Times = defaultdict(lambda: defaultdict(lambda: defaultdict(dict)))
    words: Words = defaultdict(lambda: defaultdict(set))
    for line in path.read_text(encoding="utf-8").splitlines():
        way, turn, name, layout, fault, what, value = line.split("\t")
        assert way in WAYS, line
        if what.endswith("said"):
            words[name, layout, fault][way].add(value)
        else:
            cell = times[name, layout, fault][what][int(turn)]
            assert way not in cell, line
            cell[way] = int(value) / 1000
    for case, stages in times.items():
        for what, rounds in stages.items():
            # Without a reason there are no words, in `now` and `again` alike.
            assert all(len(cell) == 3 or what == "words" and set(cell) == {"quick"} for cell in rounds.values()), (case, what)
    return times, words


def gain(cell: dict[str, float]) -> float:
    return cell["quick"] - (cell["now"] + cell["again"]) / 2


def control(cell: dict[str, float]) -> float:
    return cell["again"] - cell["now"]


def verdict(ds: list[float]) -> str:
    sign = 1 if median(ds) > 0 else -1
    if abs(median(ds)) <= 100:
        return "within 100 ms"
    if 8 * sum(sign * d > 0 for d in ds) < 7 * len(ds):
        return "open"
    return "slower" if sign > 0 else "faster"


def counted(rounds: dict[int, dict[str, float]], first: int) -> list[dict[str, float]]:
    return [cell for i, cell in sorted(rounds.items()) if i >= first]


def wholes(times: Times, what: str, first: int) -> None:
    print("| Case | Now, ms | Quick, ms | Paired difference | Range | Faster rounds | Control | Round 0 | Verdict |\n| --- | ---: | ---: | ---: | --- | ---: | --- | ---: | --- |")
    for case, stages in times.items():
        cells = counted(stages[what], first)
        ds, cs = [gain(c) for c in cells], [control(c) for c in cells]
        zero = f"{gain(stages[what][0]):+,.0f}" if first else ""
        print(f"| {', '.join(case)} | {median((c['now'] + c['again']) / 2 for c in cells):,.0f} | {median(c['quick'] for c in cells):,.0f} | {median(ds):+,.0f} | {min(ds):+,.0f} to {max(ds):+,.0f} "
              f"| {sum(d < 0 for d in ds)} of {len(ds)} | {median(cs):+,.0f} ({min(cs):+,.0f} to {max(cs):+,.0f}) | {zero} | {verdict(ds)} |")
    for case, stages in times.items():
        for i, cell in sorted(stages[what].items()):
            if gain(cell) > 100:
                print(f"- over 100 ms slower: {', '.join(case)}, round {i}: {gain(cell):+,.0f} ms, control {control(cell):+,.0f}")


def parts(times: Times, first: int) -> None:
    print("\n| Case | Way | " + " | ".join(STAGES) + " | Sum | Whole | Sum less whole |\n| --- | --- |" + " ---: |" * (len(STAGES) + 3))
    for case, stages in times.items():
        for way in ("now", "quick"):
            ways = ("now", "again") if way == "now" else ("quick",)
            values = {what: [cell[w] for cell in counted(rounds, first) for w in ways if w in cell] for what, rounds in stages.items()}
            off = median(a - b for a, b in zip(values["sum"], values["whole"], strict=True))
            whole = median(values["whole"])
            row = [f"{median(values[s]):,.0f}" if values.get(s) else "" for s in STAGES]
            flag = "" if abs(off) <= max(100, whole / 20) else " **claim 1 fails**"
            print(f"| {', '.join(case)} | {way} | {' | '.join(row)} | {median(values['sum']):,.0f} | {whole:,.0f} | {off:+,.0f}{flag} |")


def answers(words: Words) -> None:
    same = 0
    for case, ways in words.items():
        assert all(len(said) == 1 for said in ways.values()) and ways["now"] == ways["again"], (case, ways)
        (now,), (quick,) = ways["now"], ways["quick"]
        if now == quick:
            same += 1
        else:
            print(f"- other words: {', '.join(case)}: {now[:170]} … and quick: {quick[:130]} …")
    print(f"\nThe same words: {same} of {len(words)} cases.")


if __name__ == "__main__":
    here = Path(sys.argv[1])
    for part, first in (("exams", 1), ("right", 0), ("days", 0), ("long", 0), ("held", 1), ("adopted", 1), ("editor", 1)):
        path = here / f"{part}.txt"
        if path.exists():
            print(f"\n## {part}\n")
            times, words = read(path)
            wholes(times, "editor" if part == "editor" else "whole", first)
            if part != "editor":
                parts(times, first)
            answers(words)
    path = here / "pieces.txt"
    if path.exists():
        print("\n## pieces\n")
        pieces: dict[tuple[str, str], list[float]] = defaultdict(list)
        for line in path.read_text(encoding="utf-8").splitlines():
            _, _, fault, what, us = line.split("\t")
            pieces[what, fault].append(int(us) / 1000)
        print("| Piece, ms | first | middle | last |\n| --- | ---: | ---: | ---: |")
        for what in dict.fromkeys(w for w, _ in pieces):
            print(f"| {what} | " + " | ".join(f"{median(pieces[what, f]):,.1f}" for f in ("first", "middle", "last")) + " |")
