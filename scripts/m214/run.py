#!/usr/bin/env python3
"""Step M214: how much a table's evidence excludes where the result of a query without a choice is a sum. PROTOCOL.md has the rules.

    python3 scripts/m214/run.py ask DIR            # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m214/run.py time DIR           # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m214/run.py tables RUNS TIMES  # judges every line without Lean, and prints the report's tables

First `lake build` here. The reader of an explanation, and the judge that looks for results without Lean, are step M184's.
"""

from __future__ import annotations

import importlib.util
import json
import random
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
SEED = 214
HEAD = "import One\nopen Cleap.Bridge.NegTable\n"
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
M184 = M191.M184
M177 = M184.M177


def query(name: str, private: str, result: str, *guards: str) -> Any:
    return M177.Query(f"Cleap.Bridge.M214Client.{name}", ("low", "high"), tuple(private.split()), guards, result)


# Written by hand from the definitions, and not from what Lean says about them. A name is replaced by what it stands for.
NEW = (
    query("double", "x", "x + x", "low <= x", "x <= high"),
    query("pair", "x y", "x + y", "low <= x", "x <= high", "y <= 1"),
    query("renamed", "x", "x + x", "low <= x", "x <= high"),
    query("total", "x y", "x + y", "low <= x", "x <= y", "x + y <= high"),
    query("triple", "x y z", "x + y + z", "low <= x", "x <= high", "y <= 1", "z <= 1"),
    query("thrice", "x", "3 * x", "low <= x", "x <= high"),
)
SUMS = ("fibreCover", "outsideImage", "valueClash", "valueGuard", "valueTree")


def asks() -> list[Any]:
    """Step M184's 2,145 requests, and new ones."""
    out = list(M177.asks())
    for q in NEW:
        points = sorted(random.Random(f"{SEED} {q.name}").sample(list(product(range(9), repeat=2)), 9))
        out += [M177.Ask(q, p, v) for p in points for v in (*range(12), None)]
    return out


def recorded() -> list[dict[str, Any]]:
    return [json.loads(x) for x in (HERE.parent / "m184/runs.jsonl").read_text().splitlines()]


def explained(said: str) -> bool:
    return said.startswith("how much is excluded: ")


def gap(r: dict[str, Any]) -> bool:
    """Evidence that isn't an absence rule or a choice, and only a reason today."""
    return r["form"] not in ("no evidence", "absence", "alternatives") and not explained(r["said"])


def ask(out: Path) -> None:
    chosen = list(enumerate(asks()))
    jobs = M191.JOBS
    files = {f"runs{part}": HEAD + "".join(f'm214_ask "{i}" {a.lean()}\n' for i, a in chosen[part::jobs]) for part in range(jobs)}
    with ThreadPoolExecutor(jobs) as pool:
        M191.record(out / "runs.jsonl", chosen, "".join(pool.map(lambda f: M191.lean(out, *f), files.items())))


def timed() -> list[tuple[int, Any]]:
    """Every fourteenth gap, and every fortieth new request."""
    every = list(enumerate(asks()))
    old = recorded()
    return [every[r["index"]] for r in old if gap(r)][::14] + every[len(old) :][::40]


def time(out: Path) -> None:
    chosen = timed()
    M191.record(out / "times.jsonl", chosen, M191.lean(out, "time", HEAD + "".join(f'm214_time "{i}" 5 {a.lean()}\n' for i, a in chosen)))


def tables(runs: Path, times: Path) -> None:
    every = asks()
    rows = [json.loads(x) for x in runs.read_text().splitlines()]
    assert [r["index"] for r in rows] == list(range(len(every))) and [r["key"] for r in rows] == [a.key for a in every]
    old = recorded()
    # Step M191A changed what is said of a choice. Those requests aren't about this step.
    wrong = [f"{r['key']}: today's words aren't as recorded" for r, o in zip(rows, old, strict=False) if o["form"] != "alternatives" and r["before"] != o["said"]]
    counts: dict[tuple[str, str], Counter[str]] = {}
    new: dict[str, Counter[str]] = {}
    widths: Counter[tuple[str, str]] = Counter()
    made: Counter[str] = Counter()
    seen: Counter[str] = Counter()
    refused = farther = 0
    for i, (a, r) in enumerate(zip(every, rows, strict=True)):
        group = "M184" if i < len(old) else "new"
        was, now = explained(r["before"]), explained(r["said"])
        kind = "explained today" if was else "explained now" if now else "a reason" if r["form"] != "no evidence" else "no evidence"
        counts.setdefault((group, r["form"]), Counter())[kind] += 1
        if group == "new":
            new.setdefault(a.query.name.rsplit(".", 1)[1], Counter())[kind] += 1
        if was or not now:
            if r["said"] != r["before"]:
                wrong.append(f"{a.key}: other words")
            continue
        refused += r["refused"]
        if not r["refused"]:
            wrong.append(f"{a.key}: an explanation from evidence that is missing, or there twice")
        s = M184.read(r["said"])
        # An explanation of one or two cases may leave the value unsaid. Then it is the one asked for.
        s = replace(s, value=a.value if s.value is None else s.value)
        found = M177.results(a.query, a.inputs, None)
        farther += not found.complete
        wrong += [f"{a.key}: {x}" for x in M184.judge(a, s, not found.complete)]
        sums = "sum" if r["form"] in SUMS else "cycle"
        wide = M177.width(s.scope, a.value, found)
        widths[f"{sums}, {s.scope}", wide if wide != "narrower" else f"{M177.widest(found.results, a.value)} is true"] += 1
        for what, x in M184.spoiled(s):
            made[what] += 1
            seen[what] += bool(M184.judge(a, x, False))
    kinds = ("explained today", "explained now", "a reason", "no evidence")
    print("requests | evidence | " + " | ".join(kinds))
    for (g, f), c in sorted(counts.items()):
        print(f"{g} | {f} | " + " | ".join(str(c[k]) for k in kinds))
    print("\nnew query | " + " | ".join(kinds))
    for f, c in new.items():
        print(f"{f} | " + " | ".join(str(c[k]) for k in kinds))
    gained = sum(c["explained now"] for c in counts.values())
    print("\nexplained now: what is excluded, and whether more is true" + "".join(f"\n  {n:4d} {s}: {w}" for (s, w), n in sorted(widths.items())))
    print(f"\nevidence missing, or there twice: refused for {refused} of {gained}")
    print(f"an unknown without a bound, and so tried farther: {farther}")
    print("control, wrong explanations and how many were noticed" + "".join(f"\n  {w}: {seen[w]} of {n}" for w, n in made.items()))
    ts = [json.loads(x) for x in times.read_text().splitlines()]
    assert [t["index"] for t in ts] == [i for i, _ in timed()]

    def kind_of(i: int) -> str:
        r = rows[i]
        return "explained now" if r["said"] != r["before"] else "explained today" if explained(r["said"]) else "a reason" if r["form"] != "no evidence" else "no evidence"

    print("\nms, median of five: middle, 95 of 100, slowest")
    for k in dict.fromkeys(kind_of(t["index"]) for t in ts):
        mine = [t for t in ts if kind_of(t["index"]) == k]
        for word, field in (("the reply", "plainUs"), ("today's explanation", "oldUs"), ("this one", "newUs")):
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
