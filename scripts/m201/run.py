#!/usr/bin/env python3
"""Step M201: how much a table's evidence excludes where an alternative's result is a sum. PROTOCOL.md has the rules.

    python3 scripts/m201/run.py ask DIR            # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m201/run.py time DIR           # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m201/run.py tables RUNS TIMES  # judges every line without Lean, and prints the report's tables

First `lake build` here. The reader of an explanation, and the judge that tries every number without Lean, are step M191's.
"""

from __future__ import annotations

import importlib.util
import json
import random
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
SEED = 201
HEAD = "import Sums\nopen Cleap.Bridge.NegTable\n"
SLOWER = 100
"""Milliseconds. An explanation that takes more is named."""


def load(name: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{name}_run", HERE.parent / name / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{name}_run"] = module
    spec.loader.exec_module(module)
    return module


M191 = load("m191")
M191.HERE = HERE
query = M191.query

# Written by hand from the definitions, and not from what Lean says about them. A name is replaced by what it stands for.
NEW = {
    q.name: q
    for q in (
        query("M201Client.opposed", "low high", "a", ({1: "low <= a"}, "2 * a"), ({2: "a <= high"}, "a")),
        query("M201Client.beside", "low", "x y", ({1: "x <= low", 2: "y <= 2"}, "x + y"), ({3: "low + 2 <= x"}, "2 * x")),
        query("M201Client.named", "low", "x y", ({1: "2 * x <= low"}, "3 * x"), ({2: "low <= y"}, "2 * x + y")),
        query("M201Client.twin", "low", "x y", ({1: "1 <= x", 2: "x <= low"}, "2 * x"), ({3: "low + 1 <= y", 4: "low + 1 <= x"}, "x + y")),
        query("M201Client.before", "low", "x y", ({1: "x + y <= low"}, "x + y"), ({1: "x + y <= low", 2: "3 <= x"}, "2 * x")),
        query("M201Client.partly", "low", "a b", ({1: "low <= a"}, "2 * a"), ({2: "b <= low", 3: "low + 1 <= b"}, "a + (b - 1 if b else 0)")),
        query("M201Client.many", "low", "x y z", ({1: "x <= 1", 2: "y <= 1", 3: "z <= low"}, "x + y + z"), ({4: "low + 6 <= x"}, "x")),
    )
}
# Added after the freeze: in no request above a guard after a name is needed.
LATE = {q.name: q for q in (query("M201Client.later", "low", "x", ({1: "1 <= x", 2: "x <= low"}, "2 * x"), ({3: "2 * low + 5 <= x"}, "x")),)}
OLD = M191.asks()
M191.QUERIES.update(NEW | LATE)
GAPS = "isn't said, since not every alternative's evidence can be read"


def asks() -> list[Any]:
    """Step M191's 819 requests, new ones, and those added after the freeze."""
    out = [M191.Ask("M191", a.query, a.inputs, a.value) for a in OLD]
    for group, q in [*(("new", q) for q in NEW.values()), *(("late", q) for q in LATE.values())]:
        every = list(product(range(9), repeat=len(q.public)))
        points = sorted(random.Random(f"{SEED} {q.name}").sample(every, min(9, len(every))))
        out += [M191.Ask(group, q.name, p, v) for p in points for v in (*range(12), None)]
    return out


def ask(out: Path) -> None:
    chosen = list(enumerate(asks()))
    jobs = 3
    files = {f"runs{part}": HEAD + "".join(f'm201_ask "{i}" {a.lean()}\n' for i, a in chosen[part::jobs]) for part in range(jobs)}
    with ThreadPoolExecutor(jobs) as pool:
        M191.record(out / "runs.jsonl", chosen, "".join(pool.map(lambda f: M191.lean(out, *f), files.items())))


def timed() -> list[tuple[int, Any]]:
    """Every fourth of the 66 gaps, and every 25th of the new requests."""
    every = list(enumerate(asks()))
    gaps = [r["index"] for r in map(json.loads, (HERE.parent / "m191/runs.jsonl").read_text().splitlines()) if GAPS in r["said"]]
    return [every[i] for i in gaps[::4]] + [x for x in every if x[1].group == "new"][::25]


def time(out: Path) -> None:
    chosen = timed()
    M191.record(out / "times.jsonl", chosen, M191.lean(out, "time", HEAD + "".join(f'm201_time "{i}" 5 {a.lean()}\n' for i, a in chosen)))


def tables(runs: Path, times: Path) -> None:
    every = asks()
    rows = [json.loads(x) for x in runs.read_text().splitlines()]
    assert [r["index"] for r in rows] == list(range(len(every))) and [r["key"] for r in rows] == [a.key for a in every]
    recorded = [json.loads(x) for x in (HERE.parent / "m191/runs.jsonl").read_text().splitlines()]
    wrong = [f"{r['key']}: step M191's words aren't as recorded" for r, o in zip(rows, recorded, strict=False) if r["before"] != o["said"]]
    counts: dict[str, Counter[str]] = {}
    gained: Counter[tuple[str, str]] = Counter()
    left: Counter[str] = Counter()
    scopes: Counter[tuple[str, str]] = Counter()
    made: Counter[str] = Counter()
    seen: Counter[str] = Counter()
    pieces = 0
    for r in rows:
        a = every[r["index"]]
        c = counts.setdefault(a.query.removeprefix("Cleap.Bridge."), Counter())
        c["asked"] += 1
        if r["kinds"] == [] or r["kinds"][0].startswith("whole "):
            c["other"] += 1
            if r["said"] != r["before"]:
                wrong.append(f"{a.key}: other words without evidence for alternatives")
            continue
        old, new = (r[x].startswith("how much is excluded: ") for x in ("before", "said"))
        c["evidence"] += 1
        c["before"] += old
        c["now"] += new
        if old:
            if r["said"] != r["before"]:
                wrong.append(f"{a.key}: other words than step M191's")
            continue
        if not new:
            for x in r["said"].split("\n")[1:]:
                left[x.split(" (", 1)[1]] += 1
            continue
        gained[a.group, " and ".join(r["kinds"])] += 1
        s = M191.read(r["said"])
        wrong += [f"{a.key}: {x}" for x in M191.judge(a, s)]
        wide = M191.widest(a)
        scopes[s.scope, wide] += 1
        c["narrower"] += s.scope != wide
        for x in (r["missing"], r["twice"]):
            if x == "there isn't one piece of evidence for each alternative":
                pieces += 1
            else:
                wrong.append(f"{a.key}: a wrong number of pieces, and {x!r}")
        for what, x in M191.spoiled(s):
            made[what] += 1
            seen[what] += bool(M191.judge(a, x))
    print("query | asked | no evidence for alternatives | evidence | explained before | now | narrower than true, of the new ones")
    for name, c in [*counts.items(), ("all", sum(counts.values(), Counter()))]:
        print(f"{name} | {c['asked']} | {c['other']} | {c['evidence']} | {c['before']} | {c['now']} | {c['narrower']}")
    print("\nnewly explained, by the evidence")
    for (g, k), n in sorted(gained.items()):
        print(f"  {n:4d} {g:4s} {k}")
    print("\nstill not read" + "".join(f"\n  {n:4d} {k}" for k, n in sorted(left.items())) + ("" if left else ": none"))
    print("\nexcluded, and the most that is true" + "".join(f"\n  {n:4d} {s:5s} {w}" for (s, w), n in sorted(scopes.items())))
    print(f"\na piece missing or one too many: refused {pieces} of {2 * sum(gained.values())}")
    print("control, wrong explanations and how many were noticed" + "".join(f"\n  {w}: {seen[w]} of {n}" for w, n in made.items()))
    ts = [json.loads(x) for x in times.read_text().splitlines()]
    assert [t["index"] for t in ts] == [i for i, _ in timed()]
    now = {r["index"]: r for r in rows}

    def kind(i: int) -> str:
        r = now[i]
        return "explained now" if r["said"] != r["before"] else "explained before" if r["said"].startswith("how much is excluded: ") else "no evidence for alternatives, or not read"

    print("\nms, median of five: middle, 95 of 100, slowest")
    for k in dict.fromkeys(kind(t["index"]) for t in ts):
        mine = [t for t in ts if kind(t["index"]) == k]
        for word, field in (("the reply", "plainUs"), ("step M191's explanation", "oldUs"), ("this one", "newUs")):
            ys = sorted(median(t[field]) / 1000 for t in mine)
            print(f"  {k}, {len(mine)} requests, {word}: {median(ys):.0f}, {ys[len(ys) * 95 // 100]:.0f}, {ys[-1]:.0f}")
    late = sorted(((median(t["newUs"]) / 1000, t["key"]) for t in ts if median(t["newUs"]) > 1000 * SLOWER), reverse=True)
    print(f"explanations over {SLOWER} ms: {len(late)}" + "".join(f"\n  {k}: {t:.0f}" for t, k in late))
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
