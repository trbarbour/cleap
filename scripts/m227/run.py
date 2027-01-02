#!/usr/bin/env python3
"""Step M227: two guards that exclude a sum together. PROTOCOL.md has the rules.

    python3 scripts/m227/run.py ask DIR            # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m227/run.py time DIR           # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m227/run.py tables RUNS TIMES  # judges every line without Lean, and prints the report's tables

First `lake build` here. The reader of an explanation, and the judge that looks for results without Lean, are steps M184's and M191's.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
HEAD = "import Pairs\nopen Cleap.Bridge.NegTable\n"
SLOWER = 100
TIMED = 30


def load(path: Path, name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M218 = load(HERE.parent / "m218/run.py", "m218_run")
M191, M184, M177 = M218.M191, M218.M184, M218.M177
M191.HERE = HERE
explained, sums, rows_of, query = M218.explained, M218.sums, M218.rows_of, M218.query
QUERIES = load(HERE / "queries.py", "m227_queries")

# Written by hand from the definitions, and not from what Lean says about them.
A, B = "k <= a + 2 * b", "k <= 2 * a + b"
NEW = (
    query("M227Client.crossed", "a + b", A, B),
    query("M227Client.first", "a + b", A),
    query("M227Client.second", "a + b", B),
    query("M227Client.uneven", "a + b", "k <= a + 3 * b", B),
    query("M227Client.above", "a + b", "a + 2 * b <= k", "2 * a + b <= k"),
    query("M227Client.equation", "a + b", "a + 2 * b == k", B),
    query("M227Client.halves", "a + b", "k <= a + 3 * b", "k <= 3 * a + b"),
)
CHOICES = (
    M191.query("M227Client.apart", "k", "a b", ({1: A}, "a + b"), ({2: B}, "a + b")),
    M191.query("M227Client.beside", "k", "a b", ({1: A, 2: B}, "a + b"), ({3: "k <= a"}, "a")),
)
M191.QUERIES.update({q.name: q for q in CHOICES})
DRAWN = tuple(query(f"M227Drawn.{d.name}", d.result, *(g.text() for g in d.guards)) for d in QUERIES.drawn())
GROUPS = ("M218", "new", "held out")


def asks() -> list[tuple[str, Any]]:
    out = [("M218", a) for _, a in M218.asks()]
    out += [("new", M177.Ask(q, (k,), v)) for q in NEW for k in range(9) for v in range(12)]
    out += [("new", M191.Ask("new", q.name, (k,), v)) for q in CHOICES for k in range(9) for v in range(12)]
    return out + [("held out", M177.Ask(q, (k,), v)) for q in DRAWN for k in range(7) for v in range(12)]


def ask(out: Path) -> None:
    chosen = [(i, a) for i, (_, a) in enumerate(asks())]
    jobs = M191.JOBS
    files = {f"runs{part}": HEAD + "".join(f'm227_ask "{i}" {a.lean()}\n' for i, a in chosen[part::jobs]) for part in range(jobs)}
    with ThreadPoolExecutor(jobs) as pool:
        M191.record(out / "runs.jsonl", chosen, "".join(pool.map(lambda f: M191.lean(out, *f), files.items())))


def spread(xs: list[int]) -> list[int]:
    return [xs[i * len(xs) // TIMED] for i in range(TIMED)] if len(xs) > TIMED else xs


def timed(rows: list[dict[str, Any]]) -> list[int]:
    gained = [r["index"] for r in rows if explained(r["said"]) and not explained(r["before"])]
    today = [r["index"] for r in rows if sums(r) and explained(r["before"])]
    return spread(gained) + spread(today)


def time(out: Path) -> None:
    every = asks()
    chosen = [(i, every[i][1]) for i in timed(rows_of(out / "runs.jsonl"))]
    M191.record(out / "times.jsonl", chosen, M191.lean(out, "time", HEAD + "".join(f'm227_time "{i}" 5 {a.lean()}\n' for i, a in chosen)))


Row = tuple[int, int, int]
"""`p * a + q * b + c <= 0`."""


def rows(a: Any, guards: tuple[int, ...]) -> list[Row]:
    out: list[Row] = []
    for g in guards:
        text = a.query.guards[g]
        left, right = text.split("==" if "==" in text else "<=")
        c, p, q = (eval(f"({left}) - ({right})", {}, {"k": a.inputs[0], "a": x, "b": y}) for x, y in ((0, 0), (1, 0), (0, 1)))
        out.append((p - c, q - c, c))
        if "==" in text:
            out.append((c - p, c - q, -c))
    return out


def side(a: Any, guards: tuple[int, ...]) -> bool:
    """**With fractions too**: whether these guards exclude the value and all on one side of it. The least and the largest sum are at corners of the area that they allow."""
    rs = [*rows(a, guards), (-1, 0, 0), (0, -1, 0)]
    sums_: list[Fraction] = []
    for (p, q, c), (s, t, d) in combinations(rs, 2):
        det = p * t - q * s
        if det:
            x, y = Fraction(q * d - t * c, det), Fraction(s * c - p * d, det)
            if all(u * x + v * y + w <= 0 for u, v, w in rs):
                sums_.append(x + y + a.query.result.count("+ 1"))
    bounded = any(p > 0 and q > 0 for p, q, _ in rs)
    return not sums_ or min(sums_) > a.value or (bounded and max(sums_) < a.value)


def tables(runs: Path, times: Path) -> None:
    every = asks()
    said = rows_of(runs)
    assert [r["index"] for r in said] == list(range(len(every))) and [r["key"] for r in said] == [a.key for _, a in every]
    wrong = [f"{r['key']}: today's words aren't as recorded" for r, o in zip(said, rows_of(HERE.parent / "m218/runs.jsonl"), strict=False) if r["before"] != o["said"]]
    counts: dict[tuple[str, str], Counter[str]] = {}
    left: dict[str, list[str]] = {}
    gained: Counter[tuple[str, str, str]] = Counter()
    widths: Counter[tuple[str, str]] = Counter()
    made: Counter[str] = Counter()
    seen: Counter[str] = Counter()
    refused = new = enough = 0
    for (group, a), r in zip(every, said, strict=True):
        was, now = explained(r["before"]), explained(r["said"])
        kind = "explained today" if was else "explained now" if now else "a reason" if r["form"] != "no evidence" else "no evidence"
        what = "sum" if sums(r) else r["form"]
        counts.setdefault((group, what), Counter())[kind] += 1
        plain = not isinstance(a.query, str)
        if plain and what == "sum" and len(a.query.private) == 2 and "a * " not in a.query.result and a.query.result.startswith("a + b") and len(a.query.public) == 1 and a.query.public == ("k",):
            n = len(a.query.guards)
            all_ = side(a, tuple(range(n)))
            pairs = any(side(a, g) for m in (0, 1, 2) for g in combinations(range(n), m))
            if all_ != pairs:
                wrong.append(f"{a.key}: all guards are enough, and no two")
            enough += all_
            if all_ and not now:
                wrong.append(f"{a.key}: fractions are excluded too, and nothing is said")
            if not now:
                left.setdefault(a.query.name.removeprefix("Cleap.Bridge.") + ", for whole numbers only", []).append(a.key.split(" ", 1)[1])
        elif kind == "a reason" and group != "M218":
            left.setdefault((a.query.name if plain else a.query).removeprefix("Cleap.Bridge.") + f", {what}", []).append(a.key.split(" ", 1)[1])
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
            gained[group, a.query.removeprefix("Cleap.Bridge."), "a choice"] += 1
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
        gained[group, a.query.name.removeprefix("Cleap.Bridge."), f"{s.scope}, {len(guards)} guards"] += 1
        width = M177.width(s.scope, a.value, found)
        widths[s.scope, width if width != "narrower" else f"{M177.widest(found.results, a.value)} is true"] += 1
        for w, x in M184.spoiled(s):
            made[w] += 1
            seen[w] += bool(M184.judge(a, x, False))
    kinds = ("explained today", "explained now", "a reason", "no evidence")
    print("requests | evidence | " + " | ".join(kinds))
    for (g, f), c in sorted(counts.items(), key=lambda x: (GROUPS.index(x[0][0]), x[0][1])):
        print(f"{g} | {f} | " + " | ".join(str(c[k]) for k in kinds))
    print("\nexplained now, by query" + "".join(f"\n  {n:4d} {g}, {q}: {w}" for (g, q, w), n in sorted(gained.items(), key=lambda x: (GROUPS.index(x[0][0]), x[0][1:]))))
    print(f"\nsums that are excluded with fractions too: {enough}, and all of them are explained" if not wrong else "")
    print("\nstill a reason" + "".join(f"\n  {len(xs):4d} {q}: {'; '.join(xs[:4])}" for q, xs in sorted(left.items())))
    print("\nwhat is excluded, and whether more is true" + "".join(f"\n  {n:4d} {s}: {w}" for (s, w), n in sorted(widths.items())))
    print(f"\nevidence missing, or there twice: refused for {refused} of {new}")
    print("control, wrong explanations and how many were noticed" + "".join(f"\n  {w}: {seen[w]} of {n}" for w, n in made.items()))
    ts = rows_of(times) if times.exists() else []
    assert not ts or [t["index"] for t in ts] == timed(said)
    print("\nms, median of five: middle, slowest")
    late: list[str] = []
    for word, was in (("explained now", False), ("explained today", True)):
        mine = [t for t in ts if explained(said[t["index"]]["before"]) == was]
        for part, field in (("the reply", "plainUs"), ("today's explanation", "oldUs"), ("this one", "newUs")) if mine else ():
            ys = sorted(median(t[field]) / 1000 for t in mine)
            print(f"  {word}, {len(mine)} requests, {part}: {median(ys):.0f}, {ys[-1]:.0f}")
    for t in ts:
        x, y = median(t["oldUs"]) / 1000, median(t["newUs"]) / 1000
        if y > SLOWER or y - x > SLOWER:
            late.append(f"{t['key']}: {x:.0f} -> {y:.0f}")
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
