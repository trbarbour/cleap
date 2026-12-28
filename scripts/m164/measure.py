#!/usr/bin/env python3
"""Step M164: one reader for requested values. PROTOCOL.md has the rules.

    python3 scripts/m164/measure.py typed DIR         # what is answered in each way, as data; two processes
    python3 scripts/m164/measure.py judge DIR         # evidence put to other requests, and changed evidence; two processes
    python3 scripts/m164/measure.py time DIR REPEAT   # the commands timed, one process; REPEAT is 0, 1 or 2
    python3 scripts/m164/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m164/measure.py tables DIR        # the tables of the report; DIR may be scripts/m164/data

First `lake build` here. `typed` comes first, since the others read its file. Step M143's requests, its rule for the requested values and its files' form are those of `scripts/m143/measure.py`."""

from __future__ import annotations

import importlib.util
import itertools
import lzma
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from math import ceil
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "m143"


def step_m143() -> Any:
    spec = importlib.util.spec_from_file_location("m143_measure", OLD / "measure.py")
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


M143 = step_m143()
WAYS = {"find": "#logic_neg_find", "plain": "#m164_find", "find again": "#logic_neg_find"}
JOBS = 2
Numbers = tuple[int, ...]
Named = dict[str, int]
"""The private numbers under their displayed names."""


@dataclass(frozen=True)
class Query:
    """A query in Python, as functions of the names. `names` is the order in which the query binds its unknowns."""

    place: str
    names: tuple[str, ...]
    guards: tuple[Callable[[Numbers, Named], bool], ...]
    results: tuple[Callable[[Numbers, Named], int], ...]
    """One for each alternative."""
    inputs: tuple[Numbers, ...]
    most: int
    """No unknown is greater, at these inputs."""


ANY, NEW = "M154.HeldAny", "M164.HeldValues"
QUERIES = {
    "packs": Query(
        ANY,
        ("a", "b", "c"),
        (lambda i, v: 6 * v["a"] + 10 * v["b"] + 15 * v["c"] == i[0], lambda i, v: v["a"] + v["b"] + v["c"] <= i[1]),
        (lambda _, v: v["a"] + v["b"] + v["c"],),
        ((31, 3), (31, 2), (47, 5), (60, 12)),
        10,
    ),
    "week": Query(
        ANY,
        ("aMon", "aTue", "bMon", "bTue"),
        (
            lambda i, v: v["aMon"] <= i[2],
            lambda i, v: v["aTue"] <= i[2],
            lambda i, v: v["bMon"] <= i[2],
            lambda i, v: v["bTue"] <= i[2],
            lambda i, v: i[0] <= 3 * (v["aMon"] + v["aTue"]) + 2 * (v["bMon"] + v["bTue"]),
            lambda i, v: 7 * (v["aMon"] + v["aTue"]) + 5 * (v["bMon"] + v["bTue"]) <= i[1],
        ),
        (lambda _, v: v["aMon"] + v["aTue"] + v["bMon"] + v["bTue"],),
        ((0, 0, 0), (12, 28, 8), (13, 31, 8), (12, 27, 8), (13, 45, 4)),
        9,
    ),
    "steps": Query(
        ANY,
        ("a", "b"),
        (lambda i, v: i[0] <= 2 * v["a"], lambda i, v: 5 * v["a"] + v["b"] <= i[1], lambda _, v: 1 <= v["b"]),
        (lambda _, v: 4 * v["a"] + 2 * v["b"] + 1,),
        ((0, 0), (0, 1), (3, 11), (3, 10), (8, 40)),
        40,
    ),
    "evens": Query(ANY, ("a", "b"), (lambda i, v: 2 * v["a"] == 2 * v["b"] + i[0],), (lambda _, v: 2 * v["a"] + 2 * v["b"],), ((0,), (1,), (6,), (7,)), 20),
    "trio": Query(
        ANY,
        ("a", "b", "c"),
        (lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= v["b"], lambda _, v: v["b"] <= v["c"], lambda i, v: v["c"] <= i[1]),
        (lambda _, v: v["a"] + v["b"] + v["c"],),
        ((0, 0), (2, 2), (3, 2), (4, 9)),
        9,
    ),
    "chosen": Query(
        ANY,
        ("a", "b"),
        (lambda i, v: i[0] <= v["a"] + v["b"], lambda i, v: v["a"] + v["b"] <= i[1]),
        (lambda _, v: 2 * v["a"] + v["b"], lambda _, v: v["a"] + v["b"]),
        ((2, 2), (3, 2), (0, 5)),
        5,
    ),
    "capped": Query(
        ANY,
        ("a", "b"),
        (lambda i, v: i[0] <= v["a"] + v["b"], lambda i, v: v["a"] + v["b"] <= i[1]),
        (lambda _, v: v["a"] + v["b"] + min(v["a"], 1),),
        ((2, 2), (3, 2), (0, 5)),
        5,
    ),
    "backward": Query(
        NEW,
        ("c", "b", "a"),
        (lambda i, v: i[0] <= v["c"] + 2 * v["b"], lambda i, v: v["c"] + 2 * v["b"] + v["a"] <= i[1], lambda _, v: v["a"] <= 1, lambda _, v: 2 <= v["c"]),
        (lambda _, v: v["c"] + 2 * v["b"] + 3 * v["a"],),
        ((0, 1), (3, 3), (2, 4), (5, 9), (6, 5)),
        9,
    ),
    "again": Query(
        NEW,
        ("x", "x#2"),
        (lambda i, v: i[0] <= 2 * v["x"], lambda i, v: 2 * v["x"] + 2 * v["x#2"] <= i[1], lambda _, v: 3 <= v["x#2"]),
        (lambda _, v: 2 * v["x"] + 4 * v["x#2"],),
        ((0, 6), (0, 5), (3, 11), (1, 14)),
        9,
    ),
    "balance": Query(
        NEW,
        ("p", "q", "r"),
        (lambda _, v: 3 * v["p"] == v["q"] + 2 * v["r"], lambda i, v: v["p"] <= i[0], lambda _, v: v["q"] + 1 <= v["r"]),
        (lambda _, v: 3 * v["p"] + v["q"],),
        ((1,), (2,), (4,), (7,)),
        21,
    ),
    "fork": Query(
        NEW,
        ("a", "b"),
        (lambda i, v: i[0] <= v["a"] + v["b"], lambda i, v: v["a"] + v["b"] <= i[1]),
        (lambda _, v: 2 * (v["a"] + v["b"]), lambda _, v: 2 * (v["a"] + v["b"]) + 1),
        ((2, 2), (3, 2), (1, 4)),
        5,
    ),
}


def small(q: Query, most: int) -> list[Named]:
    return [dict(zip(q.names, x, strict=True)) for x in itertools.product(range(most + 1), repeat=len(q.names))]


def results(q: Query, i: Numbers) -> set[int]:
    return {r(i, v) for v in small(q, q.most) if all(g(i, v) for g in q.guards) for r in q.results}


def named() -> list[Any]:
    out = []
    for name, q in QUERIES.items():
        full = f"{q.place}.{name}"
        for i in q.inputs:
            found = results(q, i)
            for n in M143.values(found):
                term = f"{full}.reply (Request.value ({full}.input {' '.join(map(str, i))}) (.ofNat {n})) {M143.RUN}"
                out.append(M143.Request("named", f"{name}{i} {n}", term, ("open Cleap.Bridge.NegTable",), q.place.split(".")[1], full, n in found))
    for full, module in ((f"{ANY}.packs", "HeldAny"), (f"{NEW}.backward", "HeldValues"), (f"{ANY}.chosen", "HeldAny")):
        term = f"{full}.reply (Request.value (Cleap.Source.Env.cons .bot (.cons (.ofNat 3) .nil)) (.ofNat 3)) {M143.RUN}"
        out.append(M143.Request("undefined", full, term, ("open Cleap.Bridge.NegTable",), module, full))
    return out


def everything() -> list[Any]:
    return [*M143.everything(), *named()]


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Values\n" + "".join(f"import {x}\n" for x in sorted(set(modules))) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def typed(out: Path) -> None:
    rs = everything()

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"typed-{k}", [r.module for r in part], "".join(r.at_place([f"m164_typed {M143.quoted(r.key)} {r.term}"]) for r in part))
        got = {r["key"]: r for r in M143.rows(said, "TYPED")}
        assert set(got) == {r.key for r in part}, f"typed-{k}: see its log"
        return [{"set": r.group, "query": r.query, "truth": r.truth, **got[r.key]} for r in part]

    with ThreadPoolExecutor(JOBS) as pool:
        M143.write(out / "typed.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def judge(out: Path) -> None:
    """The answers to `named`, those of one query together."""
    answered = {r["key"] for r in M143.load(out / "typed.jsonl") if r["set"] == "named" and "direct" in r["plain"]}
    groups: dict[str, list[Any]] = {}
    for r in named():
        if r.key in answered:
            groups.setdefault(r.query, []).append(r)
    jobs = list(groups.items())

    def one(k: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        part = jobs[k::JOBS]
        said = lean(out, f"judge-{k}", ["HeldAny", "HeldValues"], "".join(g[0].at_place([f'm164_judge "{q}" [{", ".join(r.term for r in g)}]']) for q, g in part))
        subjects = M143.rows(said, "SUBJECT")
        assert len(subjects) == sum(len(g) for _, g in part), f"judge-{k}: see its log"
        return [{**s, "request": groups[s["key"]][s["i"]].key} for s in subjects], M143.rows(said, "JUDGED")

    with ThreadPoolExecutor(JOBS) as pool:
        parts = list(pool.map(one, range(JOBS)))
    M143.write(out / "subjects.jsonl", [s for p in parts for s in p[0]])
    M143.write(out / "judged.jsonl", [j for p in parts for j in p[1]])


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    again = M143.repeated()
    rs = [r for r in M143.everything() if r.group in ("fallbacks", "later", "held", "choice") and r.key not in again]
    rs += [r for r in M143.ada() if r.key in ("7 hours, times 1", "9 hours, times 1")] + named()
    ways = list(WAYS)
    turns = [(rs[0], ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place(f"m143_time {M143.quoted(f'{w}|{r.group}|{r.key}')} {WAYS[w]} {r.term}" for w in ws) for r, ws in turns)
    said = M143.rows(lean(out, f"time-{repeat}", [r.module for r in rs], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in said[len(ways) :]:
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "error": m["error"], "text": m["text"]})
    M143.write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("typed", "subjects", "judged")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The text of a reply, read as a person reads it

NAME = r"[^\W\d][\w#]*"
TERM = re.compile(rf"(?:(?P<times>\d+)·)?(?P<name>{NAME})|(?P<number>\d+)")


def compared(text: str, v: Named) -> bool:
    """A displayed `sum ≤ sum`. A name that isn't in `v` is an error."""

    def side(x: str) -> int:
        ms = [TERM.fullmatch(t) for t in x.split(" + ")]
        assert all(ms), x
        return sum(int(m["number"]) if m["number"] else int(m["times"] or 1) * v[m["name"]] for m in ms if m)

    left, right = text.split(" ≤ ")
    return side(left) <= side(right)


def text_right(q: Query, i: Numbers, n: int, text: str) -> bool:
    """Whether a reply to the value `n` is right about the query, with each number under the name that the text gives to it."""
    [result] = q.results
    lines = text.splitlines()
    if m := re.fullmatch(r"has a result: (\d+), with (.*)", lines[0]):
        pairs = [x.split(" = ") for x in re.split(r", | and ", m[2])]
        v = {name: int(x) for name, x in pairs}
        return len(pairs) == len(v) and set(v) == set(q.names) and all(g(i, v) for g in q.guards) and result(i, v) == int(m[1]) == n
    assert lines[0].startswith("this value is excluded"), lines[0]
    said = [(int(m[1]), m[2]) for x in lines if (m := re.fullmatch(r"  guard (\d+): (.*)", x))]
    value = [m[1] for x in lines if (m := re.fullmatch(r"  the requested value: (.*)", x))]
    tried = small(q, 5)
    follows = all(compared(g, v) for k, g in said for v in tried if q.guards[k - 1](i, v)) and all(compared(g, v) for g in value for v in tried if result(i, v) == n)
    return follows and not any(all(compared(g, v) for g in [*(g for _, g in said), *value]) for v in tried)


def exchanged(text: str, a: str, b: str) -> str:
    """The text with two names exchanged, in the numbers of a result or in the displayed lines."""

    def line(x: str) -> str:
        m = re.fullmatch(r"(has a result: \d+, with |  guard \d+: |  the requested value: )(.*)", x)
        return m[1] + re.sub(NAME, lambda n: {a: b, b: a}.get(n[0], n[0]), m[2]) if m else x

    return "\n".join(map(line, text.splitlines()))


# The tables


def said(x: dict[str, Any]) -> str:
    return str(x["direct"]["answer"]) if "direct" in x else {"yes": "yes", "no": "no"}.get(x["table"][0], "open")


def asked(key: str) -> tuple[Query, Numbers, int]:
    m = re.fullmatch(r"(\w+)\(([\d, ]*)\) (\d+)", key)
    assert m, key
    return QUERIES[m[1]], tuple(int(x) for x in m[2].split(",") if x.strip()), int(m[3])


def answers(rs: list[dict[str, Any]]) -> None:
    print("## Verdicts of the two ways\n\nset | requests | by the search: find | plain | answered at all: find | plain")
    for name in dict.fromkeys(r["set"] for r in rs):
        part = [r for r in rs if r["set"] == name]
        print(" | ".join(map(str, [name, len(part), *(sum("direct" in r[w] for r in part) for w in ("find", "plain")), *(sum(said(r[w]) != "open" for r in part) for w in ("find", "plain"))])))
    changed: Counter[str] = Counter()
    texts = []
    for r in rs:
        f, p = r["find"], r["plain"]
        assert r["truth"] is None or {said(f), said(p)} <= {"open", "yes" if r["truth"] else "no"}, f"wrong: {r['key']}"
        assert said(f) in ("open", said(p)), f"lost or changed: {r['key']}"
        if "direct" in f:
            assert "direct" in p, f"left to the table now: {r['key']}"
            changed["answered by the search in both ways"] += 1
            a, b = f["direct"], p["direct"]
            for what in ("us", "result", "rows", "derivation", "names", "value"):
                changed[f"other {what}"] += a.get(what) != b.get(what)
            changed["another text"] += f["text"] != p["text"]
            if f["text"] != p["text"]:
                texts.append(f"{r['set']} {r['key']}\n    {f['text']!r}\n    {p['text']!r}")
        elif "direct" not in p:
            assert f == p, f"another reply of the table: {r['key']}"
            changed["left to the table in both ways, with the same reply"] += 1
        else:
            changed["new by the search"] += 1
            changed["of these, open before"] += said(f) == "open"
    print(f"\nall {len(rs)}: no wrong verdict, none lost, none changed")
    for what, n in changed.items():
        print(f"  {what}: {n}")
    if texts:
        print("the texts that differ, `find` and `plain`:", *texts, sep="\n  ")
    print("left to the table: " + ", ".join(f"{k}: {n}" for k, n in Counter(r["plain"]["why"].split(".")[-1].rstrip(")") + " in " + r["set"] for r in rs if "direct" not in r["plain"]).items()))


def names(rs: list[dict[str, Any]]) -> None:
    print("\n## Names\n\nquery | replies | right | two names exchanged | noticed")
    still = []
    for name in QUERIES:
        part = [r for r in rs if r["set"] == "named" and r["key"].startswith(f"{name}(") and "direct" in r["plain"]]
        swaps = noticed = 0
        for r in part:
            q, i, n = asked(r["key"])
            text = r["plain"]["text"]
            assert text_right(q, i, n, text), f"WRONG NAMES: {r['key']}: {text}"
            for a, b in itertools.combinations(q.names, 2):
                if (other := exchanged(text, a, b)) != text:
                    swaps += 1
                    noticed += (seen := not text_right(q, i, n, other))
                    if not seen:
                        still.append(f"{r['key']} {a}/{b}: {text.splitlines()[0]}")
        if part:
            print(f"{name} | {len(part)} | {len(part)} | {swaps} | {noticed}")
    print("still true after the exchange:", *still, sep="\n  ")


def replayed(rows: list[tuple[Numbers, int]], n: int, d: dict[str, Any]) -> bool:
    sys.path.insert(0, str(OLD))
    from summary import contradiction  # type: ignore[import-not-found]

    return bool(contradiction(rows, n, d))


def valid(s: dict[str, Any], d: dict[str, Any]) -> bool:
    """Whether `d` answers the request, worked out from the query in Python."""
    q, i, n = asked(s["request"])
    if d["answer"] == "yes":
        if len(d["us"]) != len(q.names) or d["result"] != n:
            return False
        v = dict(zip(q.names, d["us"], strict=True))
        return all(g(i, v) for g in q.guards) and q.results[0](i, v) == n
    return len(d["names"]) == len(q.names) and d["value"] == n and d["rows"] == s["rows"] and replayed([(tuple(cs), k) for _, cs, k in d["rows"]], len(q.names), d["derivation"])


def rows_agree(s: dict[str, Any]) -> bool:
    """Lean's rows and the query in Python say the same of all numbers up to 6. The rows have the innermost unknown first."""
    q, i, n = asked(s["request"])
    return all(
        (all(g(i, v) for g in q.guards) and q.results[0](i, v) == n) == all(sum(c * y for c, y in zip(cs, [*v.values()][::-1], strict=True)) + k <= 0 for _, cs, k in s["rows"]) for v in small(q, 6)
    )


def verdicts(out: Path) -> None:
    subjects = {(s["key"], s["i"]): s for s in M143.load(out / "subjects.jsonl")}
    assert all(map(rows_agree, subjects.values()))
    count: Counter[tuple[str, str]] = Counter()
    for j in M143.load(out / "judged.jsonl"):
        right = "accepted" if valid(subjects[j["key"], j["i"]], j["evidence"]) else "refused"
        assert j["verdict"] == right, f"{j['key']} {j['i']}, {j['what']}: {j['verdict']}, but {right} in Python"
        count["another request" if j["what"].startswith("from") else j["what"], right] += 1
    print(f"\n## Evidence\n\n{len(subjects)} requests, {sum(count.values())} verdicts of the kernel, all as Python says")
    for what in dict.fromkeys(w for w, _ in count):
        print(f"  {what}: accepted {count[what, 'accepted']}, refused {count[what, 'refused']}")


def times(out: Path, rs: list[dict[str, Any]]) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    direct = {w: {(r["set"], r["key"]) for r in rs if "direct" in r[w]} for w in ("find", "plain")}
    groups = {n: [v for (s, _), v in mid.items() if s == n] for n in dict.fromkeys(s for s, _ in mid)}
    groups["answered by the search today"] = [v for k, v in mid.items() if k in direct["find"]]
    groups["new by the search"] = [v for k, v in mid.items() if k in direct["plain"] - direct["find"]]
    groups["left to the table"] = [v for k, v in mid.items() if k not in direct["plain"]]
    print(f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nset | requests | way | median ms | 90% | most | sum s | sum of kilo-heartbeats")
    for name, part in groups.items():
        for w in WAYS:
            xs = sorted(v[w][0] for v in part)
            print(f"{name} | {len(part)} | {w} | {statistics.median(xs):.0f} | {xs[ceil(0.9 * len(xs)) - 1]:.0f} | {xs[-1]:.0f} | {sum(xs) / 1000:.1f} | {sum(v[w][1] for v in part):.0f}")
    losses = [(k, v) for k, v in mid.items() if v["plain"][0] - v["find"][0] > 100]
    print(f"\nmore than 100 ms above `find`: {len(losses)}", *(f"{s} {k}: {v['find'][0]:.0f}, {v['plain'][0]:.0f}, again {v['find again'][0]:.0f}" for (s, k), v in losses), sep="\n  ")
    print("\neach request: ms find, plain, find again; kilo-heartbeats find, plain")
    for (s, k), v in mid.items():
        print(f"  {s} {k}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['find'][1]:.0f}, {v['plain'][1]:.0f}")


def tables(out: Path) -> None:
    rs = M143.load(out / "typed.jsonl")
    answers(rs)
    names(rs)
    verdicts(out)
    times(out, rs)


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
