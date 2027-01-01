#!/usr/bin/env python3
"""Step M218: a guard about a whole sum. PROTOCOL.md has the rules.

    python3 scripts/m218/run.py ask DIR            # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m218/run.py time DIR           # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m218/run.py tables RUNS TIMES  # judges every line without Lean, and prints the report's tables

First `lake build` here. The reader of an explanation, and the judge that looks for results without Lean, are steps M184's and M191's.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
HEAD = "import Joint\nopen Cleap.Bridge.NegTable\n"
SLOWER = 100


def load(path: Path, name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M214 = load(HERE.parent / "m214/run.py", "m214_run")
M191, M184, M177 = M214.M191, M214.M184, M214.M177
M191.HERE = HERE
QUERIES = load(HERE / "queries.py", "m218_queries")


def query(name: str, result: str, *guards: str) -> Any:
    return M177.Query(f"Cleap.Bridge.{name}", ("k",), ("a", "b"), guards, result)


# Written by hand from the definitions, and not from what Lean says about them.
NEW = (
    query("M218Client.swapped", "b + a", "k <= a + b"),
    query("M218Client.strict", "a + b", "k + 1 <= a + b"),  # k < a + b; the judge reads <= and ==
    query("M218Client.scaled", "a + b", "3 * k <= 2 * a + 3 * b + a"),
    query("M218Client.uneven", "a + b", "k <= a + 2 * b"),
    query("M218Client.crossed", "a + b", "k <= a + 2 * b", "k <= 2 * a + b"),
)
DRAWN = tuple(query(f"M218Drawn.{d.name}", d.result, *(g.text() for g in d.guards)) for d in QUERIES.drawn())
LOCAL = M191.query("M218Client.local_", "k low", "a b", ({1: "k <= a + b"}, "a + b"), ({2: "low <= a"}, "a"))
M191.QUERIES[LOCAL.name] = LOCAL
GROUPS = ("M214", "new", "held out")


def asks() -> list[tuple[str, Any]]:
    out = [("M214", a) for a in M214.asks()]
    out += [("new", M177.Ask(q, (k,), v)) for q in NEW for k in range(9) for v in range(12)]
    out += [("new", M191.Ask("new", LOCAL.name, p, v)) for p in ((3, 5), (5, 3), (4, 4), (7, 1), (0, 6), (6, 9)) for v in range(12)]
    return out + [("held out", M177.Ask(q, (k,), v)) for q in DRAWN for k in range(7) for v in range(12)]


def explained(said: str) -> bool:
    return said.startswith("how much is excluded: ")


def sums(r: dict[str, Any]) -> bool:
    return r["form"] in M214.SUMS


def ask(out: Path) -> None:
    chosen = [(i, a) for i, (_, a) in enumerate(asks())]
    jobs = M191.JOBS
    files = {f"runs{part}": HEAD + "".join(f'm218_ask "{i}" {a.lean()}\n' for i, a in chosen[part::jobs]) for part in range(jobs)}
    with ThreadPoolExecutor(jobs) as pool:
        M191.record(out / "runs.jsonl", chosen, "".join(pool.map(lambda f: M191.lean(out, *f), files.items())))


def rows_of(path: Path) -> list[dict[str, Any]]:
    return [json.loads(x) for x in path.read_text().splitlines()]


def timed(rows: list[dict[str, Any]]) -> list[int]:
    """The 23, and as many sums of step M214 that are explained today, spread evenly."""
    groups = [g for g, _ in asks()]
    old = [r for r in rows if groups[r["index"]] == "M214" and sums(r)]
    gained = [r["index"] for r in old if not explained(r["before"])]
    today = [r["index"] for r in old if explained(r["before"])]
    return gained + today[:: len(today) // 23][:23]


def time(out: Path) -> None:
    every = asks()
    chosen = [(i, every[i][1]) for i in timed(rows_of(out / "runs.jsonl"))]
    M191.record(out / "times.jsonl", chosen, M191.lean(out, "time", HEAD + "".join(f'm218_time "{i}" 5 {a.lean()}\n' for i, a in chosen)))


def enough(a: Any) -> bool:
    """Without Lean and in whole numbers: whether one guard alone excludes the value and all on one side of it."""
    far = 60
    for g in range(len(a.query.guards)):
        rs = {a_ + b_ + plus for a_ in range(far) for b_ in range(far) for plus in [a.query.result.count("+ 1")] if eval(a.query.guards[g], {}, {"k": a.inputs[0], "a": a_, "b": b_})}
        if not rs or min(rs) > a.value or max(rs) < a.value:
            return True
    return False


def tables(runs: Path, times: Path) -> None:
    every = asks()
    rows = rows_of(runs)
    assert [r["index"] for r in rows] == list(range(len(every))) and [r["key"] for r in rows] == [a.key for _, a in every]
    wrong: list[str] = []
    counts: dict[tuple[str, str], Counter[str]] = {}
    left: dict[str, list[str]] = {}
    gained: Counter[tuple[str, str, str]] = Counter()
    widths: Counter[tuple[str, str]] = Counter()
    made: Counter[str] = Counter()
    seen: Counter[str] = Counter()
    refused = new = 0
    for r, o in zip(rows, rows_of(HERE.parent / "m214/runs.jsonl"), strict=False):
        # Step M191A changed what is said of a choice after step M214's record of today's words.
        if o["form"] != "alternatives" and r["before"] != o["said"]:
            wrong.append(f"{r['key']}: today's words aren't as recorded")
    for (group, a), r in zip(every, rows, strict=True):
        was, now = explained(r["before"]), explained(r["said"])
        kind = "explained today" if was else "explained now" if now else "a reason" if r["form"] != "no evidence" else "no evidence"
        what = "sum" if sums(r) else r["form"]
        counts.setdefault((group, what), Counter())[kind] += 1
        if kind == "a reason" and group != "M214":
            name = a.query if isinstance(a.query, str) else a.query.name
            if what == "sum":
                name += ", one guard would do" if enough(a) else ", no guard does alone"
            left.setdefault(name.removeprefix("Cleap.Bridge."), []).append(a.key.split(" ", 1)[1])
        if was or not now:
            if r["said"] != r["before"]:
                wrong.append(f"{a.key}: other words")
            continue
        new += 1
        refused += r["refused"]
        if not r["refused"]:
            wrong.append(f"{a.key}: an explanation from evidence that is missing, or there twice")
        if r["form"] == "alternatives":
            t = M191.read(r["said"])
            wrong += [f"{a.key}: {x}" for x in M191.judge(a, t)]
            widths[f"a choice, {t.scope}", "exact" if M191.widest(a) == t.scope else f"{M191.widest(a)} is true"] += 1
            for w, x in M191.spoiled(t):
                made[w] += 1
                seen[w] += bool(M191.judge(a, x))
            continue
        s = M184.read(r["said"])
        s = replace(s, value=a.value if s.value is None else s.value)
        found = M177.results(a.query, a.inputs, None)
        wrong += [f"{a.key}: {x}" for x in M184.judge(a, s, not found.complete)]
        guards = [x.strip() for x in r["said"].split("\n") if x.startswith("  guard ")]
        gained[group, a.query.name.removeprefix("Cleap.Bridge."), f"{s.scope}, {len(guards)} guard"] += 1
        widths[s.scope, M177.width(s.scope, a.value, found) if M177.width(s.scope, a.value, found) != "narrower" else f"{M177.widest(found.results, a.value)} is true"] += 1
        for w, x in M184.spoiled(s):
            made[w] += 1
            seen[w] += bool(M184.judge(a, x, False))
    kinds = ("explained today", "explained now", "a reason", "no evidence")
    print("requests | evidence | " + " | ".join(kinds))
    for (g, f), c in sorted(counts.items(), key=lambda x: (GROUPS.index(x[0][0]), x[0][1])):
        print(f"{g} | {f} | " + " | ".join(str(c[k]) for k in kinds))
    print("\nexplained now, by query" + "".join(f"\n  {n:4d} {g}, {q}: {w}" for (g, q, w), n in sorted(gained.items(), key=lambda x: (GROUPS.index(x[0][0]), x[0][1:]))))
    print("\nstill a reason, outside step M214's requests" + "".join(f"\n  {len(xs):4d} {q}: {'; '.join(xs[:4])}" for q, xs in sorted(left.items())))
    print("\nwhat is excluded, and whether more is true" + "".join(f"\n  {n:4d} {s}: {w}" for (s, w), n in sorted(widths.items())))
    print(f"\nevidence missing, or there twice: refused for {refused} of {new}")
    print("control, wrong explanations and how many were noticed" + "".join(f"\n  {w}: {seen[w]} of {n}" for w, n in made.items()))
    ts = rows_of(times)
    assert [t["index"] for t in ts] == timed(rows)
    print("\nms, median of five: middle, slowest")
    late: list[str] = []
    for word, was in (("explained now", False), ("explained today", True)):
        mine = [t for t in ts if explained(rows[t["index"]]["before"]) == was]
        for part, field in (("the reply", "plainUs"), ("today's explanation", "oldUs"), ("this one", "newUs")):
            ys = sorted(median(t[field]) / 1000 for t in mine)
            print(f"  {word}, {len(mine)} requests, {part}: {median(ys):.0f}, {ys[-1]:.0f}")
    for t in ts:
        a, b = median(t["oldUs"]) / 1000, median(t["newUs"]) / 1000
        if b > SLOWER or b - a > SLOWER:
            late.append(f"{t['key']}: {a:.0f} -> {b:.0f}")
    print(f"over {SLOWER} ms, or that much more than today: {len(late)}" + "".join(f"\n  {x}" for x in late))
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
