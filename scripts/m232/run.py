#!/usr/bin/env python3
"""Step M232: what the second search shares with the first one. PROTOCOL.md has the rules.

    python3 scripts/m232/run.py ask DIR            # writes DIR/runs.jsonl, one line for each question
    python3 scripts/m232/run.py time DIR           # writes DIR/times.jsonl, one process, four rounds
    python3 scripts/m232/run.py tables RUNS TIMES  # prints the report's tables, without Lean

First `lake build` here. The recorded questions and the families of the drawn ones are step M210's."""

from __future__ import annotations

import importlib.util
import json
import os
import random
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = min(2, os.cpu_count() or 1)
HEAD = "import Ask\nopen M232Ask\n"
DRAWN = 200
ROUNDS = 4
TIMED = 48
FAMILIES = ("eq", "band", "two", "mix", "common", "behind", "wide")
COHORTS = ("recorded", "held out")


def load(path: Path, name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M210 = load(HERE.parent / "m210/measure.py", "m210_measure")


def recorded() -> list[tuple[str, Any, str]]:
    """Step M210's record: the family, the question and the answer of each one that reached the second search."""
    data = HERE.parent / "m210/data"
    out: list[tuple[str, Any, str]] = []
    for name in ("m189a", "m199", "m180a", "m188a", "held"):
        for q, r in zip(M210.questions(data, f"asked-{name}"), M210.read(data, f"replies-{name}"), strict=True):
            if M210.Reply(*r).second:
                out.append((name if name != "held" else q.keys[0].split()[0], q, M210.Reply(*r).second))
    return out


def questions() -> list[tuple[str, str, Any]]:
    """The cohort, the family and the question."""
    out = [("recorded", family, q) for family, q, _ in recorded()]
    for family in FAMILIES:
        d = random.Random(f"m232 {family}")
        out += [("held out", family, M210.Question(*M210.random_rows(d, family), [f"{family} {i}"])) for i in range(DRAWN)]
    return out


def lean(q: Any) -> str:
    return f"{q.n} [{', '.join(f'⟨0, {cs}, {c}⟩' for cs, c in q.rows)}]"


def run(out: Path, name: str, lines: list[str]) -> list[list[str]]:
    file = out / f"{name}.lean"
    file.write_text(HEAD + "".join(f"#eval {x}\n" for x in lines))
    ran = subprocess.run(["lake", "env", "lean", str(file)], cwd=HERE, capture_output=True, text=True, check=False)
    if ran.returncode:
        sys.exit(f"{file}: {(ran.stdout + ran.stderr)[-3000:]}")
    return [x.split("\t")[1:] for x in ran.stdout.splitlines() if x.startswith(("ASK\t", "TIME\t"))]


def write(path: Path, rows: list[list[str]], count: int) -> None:
    rows.sort(key=lambda r: int(r[0]))
    assert len(rows) == count, f"{len(rows)} of {count}"
    path.write_text("".join(json.dumps(r) + "\n" for r in rows))
    print(f"{path.name}: {count} questions")


def ask(out: Path) -> None:
    lines = [f"ask {i} {lean(q)}" for i, (_, _, q) in enumerate(questions())]
    with ThreadPoolExecutor(JOBS) as pool:
        got = pool.map(lambda k: run(out, f"ask{k}", lines[k::JOBS]), range(JOBS))
        write(out / "runs.jsonl", [r for rs in got for r in rs], len(lines))


def rows_of(path: Path) -> list[list[str]]:
    return [json.loads(x) for x in path.read_text().splitlines()]


def chosen(rows: list[list[str]]) -> list[int]:
    """Spread evenly over the questions that were asked both ways, half from each cohort."""
    every = questions()
    out: list[int] = []
    for cohort in COHORTS:
        mine = [int(r[0]) for r in rows if r[1] == "asked" and every[int(r[0])][0] == cohort]
        half = TIMED // 2
        out += [mine[k * len(mine) // half] for k in range(half)] if len(mine) > half else mine
    return out


def time(out: Path) -> None:
    every = questions()
    some = chosen(rows_of(out / "runs.jsonl"))
    write(out / "times.jsonl", run(out, "time", [f"time {i} {ROUNDS} {lean(every[i][2])}" for i in some]), len(some))


@dataclass(frozen=True)
class Half:
    """A half of the second search: microseconds before and in the divisions of its first round, how many there are, and for the later rounds how many, how many with the facts of a round of the first search, with its rows in order, and in any
    order; microseconds for the comparison, before the divisions and in them."""

    before: int
    dividing: int
    divisions: int
    rounds: int
    hits: int
    rows: int
    any_order: int
    compare: int
    later: int
    later_dividing: int


def half(text: str) -> Half:
    return Half(*map(int, text.split()))


def tables(runs: Path, times: Path) -> None:
    every, rows = questions(), rows_of(runs)
    assert [int(r[0]) for r in rows] == list(range(len(every)))
    wrong: list[str] = []
    counts: dict[tuple[str, str], Counter[str]] = {}
    spent: dict[str, Counter[str]] = {c: Counter() for c in COHORTS}
    begun: dict[tuple[str, str], list[int]] = {(c, h): [] for c in COHORTS for h in ("first", "second")}
    for (cohort, family, q), r in zip(every, rows, strict=True):
        c = counts.setdefault((cohort, family), Counter())
        c["questions"] += 1
        if r[1] == "no second search":
            continue
        c["second"] += 1
        if r[1] == "common":
            c["common"] += 1
            continue
        _, _, answer, same, at1, at2, one, two = r
        c["answers"] += answer != "stopped"
        if answer.startswith("yes") and not M210.right(q, answer):
            wrong.append(f"{q.keys[0]}: {answer} is no solution")
        if same != "true":
            wrong.append(f"{q.keys[0]}: another result")
        c["inside"] += at1.isdigit()
        c["order"] += at1.startswith("other") or at2.startswith("other")
        c["both"] += at1.isdigit() and at2.isdigit()
        for name, at, h in (("first", at1, half(one)), ("second", at2, half(two))):
            if at.isdigit():
                begun[cohort, name].append(int(at))
            s = spent[cohort]
            s["before"] += h.before
            s["dividing"] += h.dividing
            s["divisions"] += h.divisions
            s["shared"] += int(at) if at.isdigit() else 0
            s["rounds"] += h.rounds
            s["hits"] += h.hits
            s["rows"] += h.rows
            s["any"] += h.any_order
            s["compare"] += h.compare
            s["later"] += h.later
            s["later dividing"] += h.later_dividing
    for r, (_, _, a) in zip(rows, recorded(), strict=False):
        if r[1] == "no second search" or (r[1] == "asked" and r[2] != a):
            wrong.append(f"{r[0]}: not as step M210 recorded it: {r[2:3]}, {a}")
    keys = ("questions", "second", "answers", "common", "inside", "both", "order")
    print("questions | family | asked | second search | with an answer | common divisor | first half begins among its divisions | both halves | another order of the divisions")
    for (cohort, family), c in counts.items():
        print(f"{cohort} | {family} | " + " | ".join(str(c[k]) for k in keys))
    for cohort in COHORTS:
        total = sum((c for (x, _), c in counts.items() if x == cohort), Counter[str]())
        print(f"{cohort} | together | " + " | ".join(str(total[k]) for k in keys))
    print("\ndivisions that needn't be made again, where a half begins among them: middle, most")
    for (cohort, name), xs in begun.items():
        print(f"  {cohort}, {name} half: {median(xs):.0f}, {max(xs)}" if xs else f"  {cohort}, {name} half: none")
    print("\nwhere the second search's time goes, ms in all (two processes, beside a build)")
    for cohort, s in spent.items():
        whole = s["before"] + s["dividing"] + s["later"] + s["later dividing"]
        parts = (("before the first divisions", "before"), ("the first round's divisions", "dividing"), ("later rounds before their divisions", "later"), ("later divisions", "later dividing"))
        print(f"  {cohort}: " + "; ".join(f"{text} {s[k] / 1000:.0f} ({100 * s[k] / whole:.1f}%)" for text, k in parts))
        print(f"    divisions of the first round {s['divisions']}, of these begun with {s['shared']} ({100 * s['shared'] / s['divisions']:.1f}%)")
        print(f"    later rounds {s['rounds']}; with the facts of a round of the first search {s['hits']}, its rows in order {s['rows']}, its rows in any order {s['any']}; the comparison {s['compare'] / 1000:.1f} ms ({100 * s['compare'] / s['later']:.2f}% of their work)")
    print("\nms, median of four rounds, then the middle and the largest of the questions")
    got = [(int(r[0]), {x.split(" ", 1)[0]: median(map(int, x.split(" ")[1:])) / 1000 for x in r[1:]}) for r in rows_of(times)]
    assert sorted(i for i, _ in got) == sorted(chosen(rows))
    names = (("both", "the command's two searches"), ("joined", "the same from the marks"), ("plain", "the first search of the study, without marks"), ("marked", "the same with marks"),
             ("second", "the second search"), ("resumed", "the second search from step M221's marks"), ("inside", "the second search from among the divisions"))
    for cohort in COHORTS:
        mine = [t for i, t in got if every[i][0] == cohort]
        print(f"  {cohort}, {len(mine)} questions")
        for w, text in names:
            xs = sorted(t[w] for t in mine)
            print(f"    {text}: {median(xs):.0f}, {xs[-1]:.0f}; together {sum(xs):.0f}")
        sums = {w: sum(t[w] for t in mine) for w, _ in names}
        print(f"    the marks cost {sums['marked'] - sums['plain']:.0f} ms; they save {sums['second'] - sums['inside']:.0f} ms, step M221's {sums['second'] - sums['resumed']:.0f} ms")
        print(f"    saved of both searches, if the marks cost nothing: {100 * (sums['second'] - sums['inside']) / sums['both']:.1f}%; step M221's: {100 * (sums['second'] - sums['resumed']) / sums['both']:.1f}%")
    late = [f"{every[i][2].keys[0]}: {t['both']:.0f} -> {t['joined']:.0f}" for i, t in got if t["joined"] - t["both"] > 100]
    print(f"more than 100 ms slower in this study: {len(late)}" + "".join(f"\n  {x}" for x in late))
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]))
    if wrong:
        sys.exit(1)


def main(args: list[str]) -> None:
    match args:
        case [("ask" | "time") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"ask": ask, "time": time}[what](Path(directory).resolve())
        case ["tables", runs, times]:
            tables(Path(runs), Path(times))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
