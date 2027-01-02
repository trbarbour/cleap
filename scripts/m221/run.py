#!/usr/bin/env python3
"""Step M221: the second search from the first one's marks. PROTOCOL.md has the rules.

    python3 scripts/m221/run.py ask DIR            # writes DIR/runs.jsonl, one line for each question
    python3 scripts/m221/run.py time DIR           # writes DIR/times.jsonl, one process, four rounds
    python3 scripts/m221/run.py tables RUNS TIMES  # prints the report's tables, without Lean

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
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = min(4, os.cpu_count() or 1)
HEAD = "import Ask\nopen M221Ask\n"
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


def questions() -> list[tuple[str, str, Any]]:
    """The cohort, the family and the question: every recorded one that reached the second search, then the drawn ones."""
    data = HERE.parent / "m210/data"
    out: list[tuple[str, str, Any]] = []
    for name in ("m189a", "m199", "m180a", "m188a", "held"):
        for q, r in zip(M210.questions(data, f"asked-{name}"), M210.read(data, f"replies-{name}"), strict=True):
            if M210.Reply(*r).second:
                out.append(("recorded", name if name != "held" else q.keys[0].split()[0], q))
    for family in FAMILIES:
        d = random.Random(f"m221 {family}")
        out += [("held out", family, M210.Question(*M210.random_rows(d, family), [f"{family} {i}"])) for i in range(DRAWN)]
    return out


def recorded_answers() -> list[str]:
    data = HERE.parent / "m210/data"
    return [M210.Reply(*r).second for name in ("m189a", "m199", "m180a", "m188a", "held") for r in M210.read(data, f"replies-{name}") if M210.Reply(*r).second]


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


def tables(runs: Path, times: Path) -> None:
    every, rows = questions(), rows_of(runs)
    assert [int(r[0]) for r in rows] == list(range(len(every)))
    wrong: list[str] = []
    counts: dict[tuple[str, str], Counter[str]] = {}
    shares: dict[str, list[float]] = {c: [] for c in COHORTS}
    most = 0
    for (cohort, family, q), r in zip(every, rows, strict=True):
        c = counts.setdefault((cohort, family), Counter())
        c["questions"] += 1
        if r[1] == "no second search":
            continue
        c["second"] += 1
        c["answers"] += r[2] != "stopped"
        if r[2].startswith("yes") and not M210.right(q, r[2]):
            wrong.append(f"{q.keys[0]}: {r[2]} is no solution")
        if r[1] == "common":
            c["common"] += 1
            continue
        _, _, _, steps, used1, used2, pass1, pass2, out, same = r
        c["first"] += pass1 == "true"
        c["both"] += pass1 == pass2 == "true"
        c["out"] += out == "true"
        if same != "true":
            wrong.append(f"{q.keys[0]}: another result")
        if out == "true" and r[2] != "stopped":
            wrong.append(f"{q.keys[0]}: an answer would be left out")
        shared = int(used1) * (pass1 == "true") + int(used2) * (pass2 == "true")
        most = max(most, int(used1))
        if int(steps):
            shares[cohort].append(100 * shared / int(steps))
    for r, a in zip(rows, recorded_answers(), strict=False):
        if r[1] == "no second search" or r[2] != a:
            wrong.append(f"{r[0]}: not as step M210 recorded it: {r[2:3]}, {a}")
    print("questions | family | asked | second search | with an answer | common divisor | begins at the first mark | at both | may be left out")
    for (cohort, family), c in counts.items():
        print(f"{cohort} | {family} | " + " | ".join(str(c[k]) for k in ("questions", "second", "answers", "common", "first", "both", "out")))
    total = sum((c for c in counts.values()), Counter[str]())
    print("together | | " + " | ".join(str(total[k]) for k in ("questions", "second", "answers", "common", "first", "both", "out")))
    print(f"\nmost steps before the first divisions of a first half: {most}; the second search has 500")
    for cohort, xs in shares.items():
        xs.sort()
        print(f"{cohort}: steps of the second search that the first one had made already, in per cent: middle {median(xs):.1f}, 95 of 100 {xs[len(xs) * 95 // 100]:.1f}, most {xs[-1]:.1f}")
    print("\nms, median of four rounds, then the middle and the largest of the questions")
    got = [(int(r[0]), {x.split(" ", 1)[0]: median(map(int, x.split(" ")[1:])) / 1000 for x in r[1:]}) for r in rows_of(times)]
    assert sorted(i for i, _ in got) == sorted(chosen(rows))
    for cohort in COHORTS:
        mine = [t for i, t in got if every[i][0] == cohort]
        print(f"  {cohort}, {len(mine)} questions")
        for w, text in (("both", "the command's two searches"), ("joined", "the same from the marks"), ("first", "the first search"), ("marked", "the first search with marks"), ("second", "the second search"), ("resumed", "the second search from the marks")):
            xs = sorted(t[w] for t in mine)
            print(f"    {text}: {median(xs):.0f}, {xs[-1]:.0f}; together {sum(xs):.0f}")
        print(f"    saved of the second search: {100 * (1 - sum(t['resumed'] for t in mine) / sum(t['second'] for t in mine)):.1f} per cent; of both: {100 * (1 - sum(t['joined'] for t in mine) / sum(t['both'] for t in mine)):.1f} per cent")
    late = [f"{every[i][2].keys[0]}: {t['both']:.0f} -> {t['joined']:.0f}" for i, t in got if t["joined"] - t["both"] > 100]
    print(f"more than 100 ms slower: {len(late)}" + "".join(f"\n  {x}" for x in late))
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
