#!/usr/bin/env python3
"""Step M154: any result of a nested sum. PROTOCOL.md has the rules.

    python3 scripts/m154/measure.py typed DIR         # what is answered in each way, as data; two processes
    python3 scripts/m154/measure.py judge DIR         # evidence put to other requests, and changed evidence; two processes
    python3 scripts/m154/measure.py time DIR REPEAT   # the commands timed, one process; REPEAT is 0, 1, …
    python3 scripts/m154/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m154/measure.py tables DIR        # the tables of the report; DIR may be scripts/m154/data

First `lake build` here. `typed` comes first, since the others read its file. The runs' files, the replay of a derivation and the clock are step M143's (`scripts/m143`)."""

from __future__ import annotations

import itertools
import json
import lzma
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from math import ceil
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "m143"
RUN = "⟨0, Cleap.Bridge.defaultSchedule, 2⟩"
WAYS = {"show": "#logic_neg_show", "find": "#logic_neg_find", "any": "#m154_find", "find again": "#logic_neg_find"}
JOBS = 2
Numbers = tuple[int, ...]


@dataclass(frozen=True)
class Query:
    """A query of `HeldAny.lean` in Python. The unknowns are in the order in which the query binds them."""

    kind: str
    unknowns: int
    holds: Callable[[Numbers, Numbers], bool]
    result: Callable[[Numbers, Numbers], int]
    asked: dict[Numbers, bool]
    """The inputs, and whether there is a result. `tried` checks each answer that numbers up to `UP` can settle."""


UP = 9
QUERIES = {
    "trio": Query(
        "nested", 3, lambda i, x: i[0] <= x[0] <= x[1] <= x[2] <= i[1], lambda _, x: sum(x), {(0, 0): True, (2, 2): True, (3, 2): False, (4, 9): True, (10**30, 7): False, (10**30, 10**30): True}
    ),
    "packs": Query(
        "named",
        3,
        lambda i, x: 6 * x[0] + 10 * x[1] + 15 * x[2] == i[0] and sum(x) <= i[1],
        lambda _, x: sum(x),
        {(31, 3): True, (31, 2): False, (29, 9): False, (47, 5): True, (47, 4): False, (60, 4): True, (60, 3): False},
    ),
    "week": Query(
        "named",
        4,
        lambda i, x: max(x) <= i[2] and i[0] <= 3 * (x[0] + x[1]) + 2 * (x[2] + x[3]) and 7 * (x[0] + x[1]) + 5 * (x[2] + x[3]) <= i[1],
        lambda _, x: sum(x),
        {(0, 0, 0): True, (12, 28, 8): True, (12, 27, 8): False, (13, 31, 8): True, (13, 30, 8): False, (12, 28, 1): False, (9, 23, 1): False},
    ),
    "steps": Query(
        "named",
        2,
        lambda i, x: i[0] <= 2 * x[0] and 5 * x[0] + x[1] <= i[1] and 1 <= x[1],
        lambda _, x: 4 * x[0] + 2 * x[1] + 1,
        {(0, 0): False, (0, 1): True, (3, 11): True, (3, 10): False, (8, 40): True},
    ),
    "evens": Query("named", 2, lambda i, x: 2 * x[0] == 2 * x[1] + i[0], lambda _, x: 2 * x[0] + 2 * x[1], {(0,): True, (1,): False, (6,): True, (7,): False, (10**30,): True, (10**30 + 1,): False}),
    "boxes": Query(
        "named",
        3,
        lambda i, x: i[0] <= x[0] and 2000 * (x[1] + x[2]) + i[1] <= 2000 * x[0] <= 2000 * (x[1] + x[2]) + 1999,
        lambda _, x: x[1] + x[2],
        {(5, 0): True, (5, 1): False, (0, 1999): False},
    ),
    "chosen": Query("other", 3, lambda i, x: i[0] <= x[0] + x[1] <= i[1] and x[2] < 2, lambda _, x: x[0] + x[1] + x[0] * x[2], {(2, 2): True, (3, 2): False, (0, 5): True}),
    "capped": Query("other", 2, lambda i, x: i[0] <= x[0] + x[1] <= i[1], lambda _, x: x[0] + x[1] + min(x[0], 1), {(2, 2): True, (3, 2): False, (0, 5): True}),
}


@cache
def tried(q: str, i: Numbers) -> bool:
    """Some numbers up to `UP` give a result."""
    query = QUERIES[q]
    return any(query.holds(i, x) for x in itertools.product(range(UP + 1), repeat=query.unknowns))


# Where no numbers are found, the reason that there are none, or the numbers.
for name, query in QUERIES.items():
    for i, answer in query.asked.items():
        assert not tried(name, i) or answer, (name, i)
        assert tried(name, i) or not answer or max(i) == 10**30, (name, i)


@dataclass(frozen=True)
class Request:
    """A request as Lean text, at the place where it stands."""

    group: str
    key: str
    term: str
    scope: tuple[str, ...]
    module: str
    query: str
    inputs: Numbers = ()
    truth: bool | None = None

    def at_place(self, commands: Iterable[str]) -> str:
        spaces = [x.removeprefix("namespace ") for x in self.scope if x.startswith("namespace ")]
        return "\n".join(["section", *self.scope, *commands, *(f"end {x}" for x in reversed(spaces)), "end", ""])


def held() -> list[Request]:
    scope = ("open M154.HeldAny Cleap.Bridge.NegTable",)
    return [
        Request(q.kind, f"{name}{i}", f"{name}.replyAny (Request.any ({name}.input {' '.join(map(str, i))})) {RUN}", scope, "HeldAny", name, i, answer)
        for name, q in QUERIES.items()
        for i, answer in q.asked.items()
    ]


PLACES = """A4Tests.lean:188:cs.any A4Tests.lean:190:cs.any M7MaxTests.lean:56:maxF.any M8Tests.lean:40:sides.any M8Tests.lean:41:sides.any M8Tests.lean:44:unreadSide.any M8Tests.lean:45:sidesBare.any
M8Tests.lean:251:readTwice.any""".split()


def existing() -> list[Request]:
    """All different requests of step M138 for any result that `#logic_neg_find` leaves to the table because of the query's form."""
    texts = {r["key"].split("/")[-1]: r for r in map(json.loads, (OLD / "requests.jsonl").read_text().splitlines())}
    found = [Request("existing", k, texts[k]["term"], tuple(texts[k]["scope"]), texts[k]["module"], k) for k in PLACES]
    scope = ("open M138.HeldOut Cleap.Bridge.NegTable",)
    for name, inputs, right in (("either", (0, 1, 2, 7, 10, 24), {0, 10, 24}), ("split", (0, 4, 7, 10, 13, 35), {0, 7, 10, 35})):
        found += [Request("existing", f"{name}{i}", f"{name}.replyAny (Request.any ({name}.input {i})) {RUN}", scope, "HeldOut", name, (i,), i in right) for i in inputs]
    return found


def everything() -> list[Request]:
    return [*held(), *existing()]


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Named\n" + "".join(f"import {x}\n" for x in sorted(set(modules))) + body)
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


def typed(out: Path) -> None:
    rs = everything()

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"typed-{k}", [r.module for r in part], "".join(r.at_place([f'm154_typed "{r.key}" {r.term}']) for r in part))
        got = {r["key"]: r for r in rows(said, "TYPED")}
        assert set(got) == {r.key for r in part}, f"typed-{k}: see its log"
        return [{"set": r.group, "query": r.query, "inputs": r.inputs, "truth": r.truth, **got[r.key]} for r in part]

    with ThreadPoolExecutor(JOBS) as pool:
        write(out / "typed.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def judge(out: Path) -> None:
    """The requests that step M154 answers, those of one query together."""
    answered = {r["key"] for r in load(out / "typed.jsonl") if "direct" in r["any"]}
    groups: dict[str, list[Request]] = {}
    for r in everything():
        if r.key in answered:
            groups.setdefault(r.query, []).append(r)
    jobs = list(groups.items())

    def one(k: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        part = jobs[k::JOBS]
        said = lean(out, f"judge-{k}", [r.module for _, g in part for r in g], "".join(g[0].at_place([f'm154_judge "{q}" [{", ".join(r.term for r in g)}]']) for q, g in part))
        subjects = rows(said, "SUBJECT")
        assert len(subjects) == sum(len(g) for _, g in part), f"judge-{k}: see its log"
        return [{**s, "inputs": groups[s["key"]][s["i"]].inputs} for s in subjects], rows(said, "JUDGED")

    with ThreadPoolExecutor(JOBS) as pool:
        parts = list(pool.map(one, range(JOBS)))
    write(out / "subjects.jsonl", [s for p in parts for s in p[0]])
    write(out / "judged.jsonl", [j for p in parts for j in p[1]])


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    rs, ways = everything(), list(WAYS)
    turns = [(rs[0], ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place(f'm143_time "{w}|{r.group}|{r.key}" {WAYS[w]} {r.term}' for w in ws) for r, ws in turns)
    said = rows(lean(out, f"time-{repeat}", [r.module for r in rs], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in said[len(ways) :]:
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "error": m["error"], "text": m["text"]})
    write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


# The tables


def contradiction(rs: list[tuple[Numbers, int]], n: int, d: dict[str, Any]) -> bool:
    sys.path.insert(0, str(OLD))
    from summary import contradiction as replay  # type: ignore[import-not-found]

    return bool(replay(rs, n, d))


def system(s: dict[str, Any]) -> list[tuple[Numbers, int]]:
    return [(tuple(cs), k) for _, cs, k in s["rows"]]


def valid(s: dict[str, Any], d: dict[str, Any]) -> bool:
    """Whether `d` answers the request, worked out from the query in Python and not from Lean's rows."""
    q, i = QUERIES[s["key"]], tuple(s["inputs"])
    if d["answer"] == "yes":
        x = tuple(d["us"])
        return len(x) == q.unknowns and q.holds(i, x) and q.result(i, x) == d["result"]
    return len(d["names"]) == q.unknowns and d["value"] is None and d["rows"] == s["rows"] and contradiction(system(d), q.unknowns, d["derivation"])


def rows_agree(s: dict[str, Any]) -> bool:
    """Lean's rows and the query in Python say the same of all small numbers. The rows have the innermost unknown first."""
    q, i = QUERIES[s["key"]], tuple(s["inputs"])
    return all(q.holds(i, x) == all(sum(c * y for c, y in zip(cs, x[::-1], strict=True)) + k <= 0 for cs, k in system(s)) for x in itertools.product(range(7), repeat=q.unknowns))


def said(x: dict[str, Any]) -> str:
    return str(x["direct"]["answer"]) if "direct" in x else {"yes": "yes", "no": "no"}.get(x["table"][0], "open")


def tables(out: Path) -> None:
    rs = load(out / "typed.jsonl")
    print("## Answers\n\nset | requests | direct: find | direct: any | answered: show | find | any | new answers")
    for name in dict.fromkeys(r["set"] for r in rs):
        part = [r for r in rs if r["set"] == name]
        direct = [sum("direct" in r[w] for r in part) for w in ("find", "any")]
        answered = [sum(r["show"][0] in ("yes", "no") for r in part), *(sum(said(r[w]) != "open" for r in part) for w in ("find", "any"))]
        new = [r["key"] for r in part if said(r["find"]) == "open" != said(r["any"])]
        print(" | ".join(map(str, [name, len(part), *direct, *answered, len(new)])))
    for r in rs:
        answers = {a for a in (said(r["find"]), said(r["any"]), r["show"][0]) if a in ("yes", "no")}
        assert len(answers) <= 1, f"two answers: {r['key']}"
        assert r["truth"] is None or not answers or answers == {"yes" if r["truth"] else "no"}, f"wrong: {r['key']}"
        assert said(r["find"]) == "open" or said(r["any"]) == said(r["find"]), f"an answer is lost: {r['key']}"
    print(f"all {len(rs)}: no wrong answer, none lost\n\nnot answered directly, with the reason:")
    for r in rs:
        if "direct" not in r["any"]:
            print(f"  {r['set']} {r['key']}: {r['any']['why']}; {said(r['any'])}")

    subjects = {(s["key"], s["i"]): s for s in load(out / "subjects.jsonl")}
    assert all(map(rows_agree, subjects.values()))
    count: Counter[tuple[str, str]] = Counter()
    for j in load(out / "judged.jsonl"):
        right = "accepted" if valid(subjects[j["key"], j["i"]], j["evidence"]) else "refused"
        assert j["verdict"] == right, f"{j['key']} {j['i']}, {j['what']}: {j['verdict']}, but {right} in Python"
        count["another request" if j["what"].startswith("from") else j["what"], right] += 1
    print(f"\n## Verdicts\n\n{len(subjects)} requests, {sum(count.values())} verdicts, all as Python says")
    for what in dict.fromkeys(w for w, _ in count):
        print(f"  {what}: accepted {count[what, 'accepted']}, refused {count[what, 'refused']}")

    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in load(p)] or load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    direct_now = {r["key"] for r in rs if "direct" in r["any"]}
    print(f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nset | requests | way | median ms | 90% | most | sum s | sum of kilo-heartbeats")
    groups = {n: [v for (s, _), v in mid.items() if s == n] for n in dict.fromkeys(s for s, _ in mid)}
    groups["answered directly by `any`"] = [v for (_, k), v in mid.items() if k in direct_now]
    groups["left to the table by `any`"] = [v for (_, k), v in mid.items() if k not in direct_now]
    for name, part in groups.items():
        for w in WAYS:
            xs = sorted(v[w][0] for v in part)
            print(f"{name} | {len(part)} | {w} | {statistics.median(xs):.0f} | {xs[ceil(0.9 * len(xs)) - 1]:.0f} | {xs[-1]:.0f} | {sum(xs) / 1000:.1f} | {sum(v[w][1] for v in part):.0f}")
    print("\neach request: ms show, find, any, find again; kilo-heartbeats find, any; more than 100 ms above `find` is marked")
    for (s, k), v in mid.items():
        print(f"  {s} {k}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['find'][1]:.0f}, {v['any'][1]:.0f}" + (" LOSS" if v["any"][0] - v["find"][0] > 100 else ""))
    print(f"\nerrors: {dict(Counter(r['way'] for r in runs if r['error']))}")


def main(args: list[str]) -> None:
    match args:
        case [("typed" | "judge" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"typed": typed, "judge": judge, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
