#!/usr/bin/env python3
"""Step M143: requested values of sums. PROTOCOL.md has the rules.

    python3 scripts/m143/measure.py typed DIR [SET …]   # what is answered in each way, as data; two processes
    python3 scripts/m143/measure.py judge DIR           # evidence put to other requests, and changed evidence; two processes
    python3 scripts/m143/measure.py time DIR REPEAT     # the commands timed, one process; REPEAT is 0, 1 or 2
    python3 scripts/m143/measure.py pack DIR            # every record, compressed, into data/

First `lake build` here. `typed` comes first, since the others read its file. `summary.py` makes the tables."""

from __future__ import annotations

import itertools
import json
import lzma
import subprocess
import sys
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lu3"))
import check as lu3  # type: ignore[import-not-found]  # noqa: E402

RUN = "⟨0, Cleap.Bridge.defaultSchedule, 2⟩"
WAYS = {"show": "#logic_neg_show", "find": "#logic_neg_find", "sums": "#m143_find", "find again": "#logic_neg_find"}
JOBS = 2


@dataclass(frozen=True)
class Request:
    """A request as Lean text, at the place where it stands."""

    group: str
    key: str
    term: str
    scope: tuple[str, ...]
    module: str
    query: str
    """Evidence is put to all requests of the same query."""
    truth: bool | None = None
    """The right answer, where it is known without Lean."""

    def at_place(self, commands: Iterable[str]) -> str:
        """The commands under the namespaces and `open` lines of the place."""
        spaces = [x.removeprefix("namespace ") for x in self.scope if x.startswith("namespace ")]
        return "\n".join(["section", *self.scope, *commands, *(f"end {x}" for x in reversed(spaces)), "end", ""])


# The requests


def frozen() -> list[Request]:
    """The texts of `requests.jsonl`. One that repeats another request keeps its own place."""
    rs = [json.loads(x) for x in (HERE / "requests.jsonl").read_text().splitlines()]
    return [Request(r["set"], r["key"], r["term"], tuple(r["scope"]), r["module"], f"{r['module']} {r['scope']} {r['term'].split('.reply')[0]}") for r in rs]


def repeated() -> set[str]:
    return {r["key"] for r in map(json.loads, (HERE / "requests.jsonl").read_text().splitlines()) if r["same as"] is not None}


def ada() -> list[Request]:
    def ask(m: int, h: int, right: bool) -> Request:
        scope = ("open Cleap.Bridge.LU3Client Cleap.Bridge.NegTable",)
        return Request("ada", f"{h} hours, times {m}", f"LU3Repeat.hours {lu3.BASE.times(m).lean()} {h * m}", scope, "Repeat", "ada", right)

    right = {h: lu3.with_total(lu3.BASE, h) for h in range(11)}
    # A plan times `m` is a plan. With 9 hours for Ada the other 13 cost at least 26, so 53 in all, and that is too much at every `m`.
    asked = [ask(1, h, r) for h, r in right.items()] + [ask(m, h, right[h]) for m in (4, 10**9) for h in (7, 9)]
    return asked + [replace(r, group="ada by a guard", key=f"{r.key}, by a guard", term=r.term.replace("LU3Repeat.", "M143.Total."), module="Total", query="ada by a guard") for r in asked]


UP = range(41)
QUERIES: dict[str, tuple[list[tuple[int, ...]], Callable[[tuple[int, ...]], set[int]]]] = {
    "coins": ([(1,), (7,), (8,), (23,), (60,)], lambda i: {a + b for a in UP for b in UP if 3 * a + 5 * b == i[0]}),
    "packs": ([(29, 1), (31, 1), (47, 3), (60, 0), (60, 4)], lambda i: {a + b + c for a in UP for b in UP for c in range(i[1] + 1) if 6 * a + 10 * b + 15 * c == i[0]}),
    "mixed": ([(0,), (1,), (2,), (9,)], lambda i: {2 * a + b + 1 for a in range(i[0] + 1) for b in range(a + 1)}),
    "doubled": ([(0, 0), (3, 5), (4, 3), (10, 12)], lambda i: {2 * s for s in range(i[0], i[1] + 1)}),
    "shifted": ([(0, 2), (2, 5), (3, 2), (4, 9)], lambda i: {a + b + i[0] for a in UP for b in range(i[1] + 1) if a + i[0] <= b}),
    "either": ([(0,), (2,), (5,)], lambda i: {2 * a for a in range(i[0] + 1)} | {2 * b + 1 for b in range(i[0] + 1)}),
}


def values(rs: set[int]) -> list[int]:
    """The rule for the requested values. Without a result: 0 and 3."""
    if not rs:
        return [0, 3]
    lo, hi = min(rs), max(rs)
    gap = [n for n in range(lo, hi) if n not in rs][:1]
    return sorted({*([lo - 1] if lo else []), lo, *gap, hi, hi + 1})


def held() -> list[Request]:
    out = []
    for q, (inputs, results) in QUERIES.items():
        for i in inputs:
            for n in values(results(i)):
                term = f"{q}.reply (Request.value ({q}.input {' '.join(map(str, i))}) (.ofNat {n})) {RUN}"
                scope = ("open M143.HeldSums Cleap.Bridge.NegTable",)
                out.append(Request("choice" if q == "either" else "held", f"{q}{i} {n}", term, scope, "HeldSums", q, n in results(i)))
    return out


def everything() -> list[Request]:
    return [*frozen(), *ada(), *held()]


# The runs


def quoted(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Sums\n" + "".join(f"import {m}\n" for m in sorted(set(modules))) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def rows(said: str, tag: str) -> list[dict[str, Any]]:
    return [json.loads(x.removeprefix(tag + "\t")) for x in said.splitlines() if x.startswith(tag + "\t")]


def write(path: Path, rs: Iterable[dict[str, Any]]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rs))


def load(path: Path) -> list[dict[str, Any]]:
    """The records of a file, or of its compressed copy (`data/`)."""
    text = path.read_text() if path.exists() else lzma.decompress(path.with_name(path.name + ".xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("typed", "subjects", "judged")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


def typed(out: Path, only: Sequence[str]) -> None:
    rs = [r for r in everything() if not only or r.group in only]

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"typed-{k}", [r.module for r in part], "".join(r.at_place([f"m143_typed {quoted(r.key)} {r.term}"]) for r in part))
        got = {r["key"]: r for r in rows(said, "TYPED")}
        assert set(got) == {r.key for r in part}, f"typed-{k}: see its log"
        return [{"set": r.group, "truth": r.truth, **got[r.key]} for r in part]

    with ThreadPoolExecutor(JOBS) as pool:
        found = [r for part in pool.map(one, range(JOBS)) for r in part]
    kept = [r for r in load(out / "typed.jsonl") if r["set"] not in only] if only and (out / "typed.jsonl").exists() else []
    write(out / "typed.jsonl", [*kept, *found])
    print(f"{len(found)} requests")


def judge(out: Path) -> None:
    """Only requests that the variant answers and `#logic_neg_find` doesn't, as only these have rows of step M143."""
    answered = {(r["set"], r["key"]) for r in load(out / "typed.jsonl") if "direct" in r["sums"] and "direct" not in r["find"]}
    groups: dict[str, list[Request]] = {}
    for r in everything():
        if (r.group, r.key) in answered and r.key not in repeated():
            groups.setdefault(r.query, []).append(r)
    jobs = list(groups.values())

    def one(k: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        part = [(i, g) for i, g in enumerate(jobs) if i % JOBS == k]
        body = "".join(g[0].at_place([f'm143_judge "{i}" [{", ".join(r.term for r in g)}]']) for i, g in part)
        said = lean(out, f"judge-{k}", [r.module for _, g in part for r in g], body)
        subjects, judged = rows(said, "SUBJECT"), rows(said, "JUDGED")
        assert len(subjects) == sum(len(g) for _, g in part), f"judge-{k}: see its log"
        return [{**s, "request": jobs[int(s["key"])][s["i"]].key} for s in subjects], judged

    with ThreadPoolExecutor(JOBS) as pool:
        parts = list(pool.map(one, range(JOBS)))
    write(out / "subjects.jsonl", [s for p in parts for s in p[0]])
    write(out / "judged.jsonl", [j for p in parts for j in p[1]])
    print(f"{sum(len(p[1]) for p in parts)} verdicts")


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    again = repeated()
    rs = [r for r in everything() if r.group in ("fallbacks", "later", "held", "choice") and r.key not in again]
    rs += [r for r in ada() if r.key in ("7 hours, times 1", "9 hours, times 1")]
    ways = list(WAYS)
    warm = replace(rs[0], key="warm")
    turns = [(warm, ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place(f"m143_time {quoted(f'{w}|{r.group}|{r.key}')} {WAYS[w]} {r.term}" for w in ws) for r, ws in turns)
    said = rows(lean(out, f"time-{repeat}", [r.module for r in rs], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in itertools.islice(said, len(ways), None):
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "error": m["error"], "text": m["text"]})
    write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


def main(args: list[str]) -> None:
    match args:
        case ["typed", directory, *only]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            typed(Path(directory).resolve(), only)
        case ["judge", directory]:
            judge(Path(directory).resolve())
        case ["pack", directory]:
            pack(Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
