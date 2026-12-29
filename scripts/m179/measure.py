#!/usr/bin/env python3
"""Step M179: queries with choices, asked for one value. PROTOCOL.md has the rules.

    python3 scripts/m179/measure.py time DIR REPEAT   # the requests about queries with choices, in one process; REPEAT is 0 to 2
    python3 scripts/m179/measure.py asked DIR         # steps M170's and M174's 877 requests, each once; three processes
    python3 scripts/m179/measure.py sweep DIR         # step M143A's 941 requests before and now, each once; three processes
    python3 scripts/m179/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m179/measure.py tables DIR        # the tables of the report; DIR may be scripts/m179/data

First `lake build` here. The reader of a displayed guard is step M163's, and the runs are step M170A's."""

from __future__ import annotations

import importlib.util
import itertools
import lzma
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#logic_neg_find", "now": "#m179_find", "before again": "#logic_neg_find"}
SLOWER = 100
"""Milliseconds. A median loss above this is named."""


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M178A = load("m178a_measure", HERE.parent / "m178a" / "measure.py")
M170A, M178 = M178A.M170A, M178A.M178
M170A.HERE = HERE  # its runs then use this directory's build
M174, M143, M163 = M170A.M174, M170A.M143, M170A.M174.M163

Numbers = tuple[int, ...]
Named = dict[str, int]


# The queries


@dataclass(frozen=True)
class Way:
    """One alternative: the names that its text has, its guards in the order of the query, and its result."""

    names: tuple[str, ...]
    guards: tuple[Callable[[Numbers, Named], bool], ...]
    result: Callable[[Numbers, Named], int]


@dataclass(frozen=True)
class Query:
    ways: tuple[Way, ...]
    values: dict[Numbers, dict[int, bool]]
    """The held-out requests: inputs, values and whether each is a result, worked out by hand."""


def trap(names: tuple[str, ...], p: int, q: int, s: int, k: int, a: str, b: str, result: Callable[[Numbers, Named], int]) -> Way:
    """The guards of `stops`: `1 ≤ k · (a - 3b) ≤ 2` can't hold."""
    return Way(names, (lambda _, v: s <= p * v[a] + q * v[b], lambda _, v: k * v[a] + v["x"] <= 3 * k * v[b] + 3, lambda _, v: 1 <= v["x"], lambda _, v: 3 * k * v[b] + v["x"] <= k * v[a]), result)


def picks(first: str, second: str) -> tuple[Way, ...]:
    def way(x: str, y: str) -> Way:
        return Way(("a", "b", "c"), (lambda _, v: v["a"] <= 2, lambda _, v: v["b"] == 5, lambda _, v: v["c"] == 11, lambda i, v: i[0] <= v[x]), lambda _, v: v[x] + v[y])

    return tuple(way(x, y) for x, y in itertools.product(first, second))


def read_twice(k: int) -> Way:
    return Way(("a",), (lambda i, v: v["a"] + k <= i[0], lambda i, v: i[0] + 1 <= v["a"] + k), lambda _, v: v["a"] + k)


# The run showed one mistake in the truth that was written down before it: 2,399,999,997 for `fares` was called no result, but it is `2·a + 1` with `a = 1199999998`.
HELD: dict[str, Query] = {
    "fares": Query(
        (Way(("a",), (lambda i, v: i[0] <= 3 * v["a"],), lambda _, v: 2 * v["a"] + 1), Way(("a",), (lambda i, v: i[0] <= 5 * v["a"],), lambda _, v: 4 * v["a"] + 1)),
        {
            (10,): {7: False, 8: False, 9: True, 11: True, 12: False, 13: True},
            (40,): {28: False, 29: True, 31: True, 33: True, 34: False},
            (0,): {0: False, 1: True},
            (3 * 10**9,): {2 * 10**9 + 1: True, 2 * 10**9 - 1: False, 24 * 10**8 + 1: True, 24 * 10**8 - 3: True},
        },
    ),
    "parcels": Query(
        (Way(("a", "b"), (lambda i, v: 4 * v["a"] + 6 * v["b"] == i[0],), lambda _, v: 2 * v["a"] + v["b"]), Way(("a", "b"), (lambda i, v: 4 * v["a"] + 6 * v["b"] == i[0],), lambda _, v: 3 * v["b"])),
        {(24,): {12: True, 8: True, 4: True, 6: True, 0: True, 5: False, 10: False}, (7,): {3: False, 4: False}, (10,): {3: True, 2: False}},
    ),
    "shift": Query(
        (Way(("d",), (lambda i, v: i[0] <= v["d"], lambda i, v: v["d"] <= i[0] + 2), lambda _, v: 2 * v["d"]), Way(("d",), (lambda i, v: v["d"] + 3 == i[0],), lambda _, v: v["d"])),
        {(8,): {5: True, 16: True, 20: True, 17: False, 22: False, 6: False}, (2,): {4: True, 0: False}, (3,): {0: True, 6: True, 1: False}},
    ),
    "six": Query(picks("abc", "ab"), {(0,): {4: True, 7: True, 10: True, 13: True, 16: True, 8: False, 14: False}, (6,): {11: True, 16: True, 10: False}, (12,): {16: False}}),
    "gate": Query(
        (Way(("a",), (lambda i, _: i[0] <= 5,), lambda *_: 2), Way(("a",), (lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= 9), lambda _, v: 2 * v["a"])),
        {(5,): {2: True, 10: True, 18: True, 3: False, 8: False}, (6,): {2: False, 12: True, 20: False}, (0,): {2: True, 1: False}},
    ),
    "jam": Query(
        (
            Way(("a", "b", "x", "y"), (lambda i, v: i[0] <= v["y"], lambda _, v: v["y"] <= 7), lambda _, v: v["y"]),
            trap(("a", "b", "x", "y"), 700000000027, 1100000000053, 3 * 10**12, 11, "a", "b", lambda _, v: 2 * v["y"]),
        ),
        {(4,): {4: True, 7: True, 8: False, 3: False}, (8,): {7: False}},
    ),
    "ninth": Query(picks("abc", "abc"), {(0,): {22: True, 4: True, 8: False}, (6,): {22: True, 10: False}}),
}

OLD: dict[str, tuple[Way, ...]] = {
    **{name: tuple(Way(q.names, a.guards, a.result) for a in q.alternatives) for name, q in M178.QUERIES.items()},
    "stops": (
        trap(("a", "b", "x"), 200000000009, 1000000000015, 10**12, 9, "a", "b", lambda _, v: v["a"]),
        Way(("a", "b", "x"), (lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= 5), lambda _, v: v["a"]),
    ),
    "halts": (
        trap(("a", "b", "x"), 200000000009, 1000000000015, 10**12, 9, "a", "b", lambda _, v: v["a"]),
        trap(("a", "b", "x"), 200000000009, 1000000000015, 10**12, 9, "b", "a", lambda _, v: v["b"]),
        Way(("a", "b", "x"), (lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= 5), lambda _, v: v["a"]),
    ),
    "chosen": tuple(Way(("a", "b"), (lambda i, v: i[0] <= v["a"] + v["b"], lambda i, v: v["a"] + v["b"] <= i[1]), r) for r in (lambda _, v: 2 * v["a"] + v["b"], lambda _, v: v["a"] + v["b"])),
    "capped": (Way(("a", "b"), (lambda i, v: i[0] <= v["a"] + v["b"], lambda i, v: v["a"] + v["b"] <= i[1]), lambda _, v: v["a"] + v["b"] + min(v["a"], 1)),),
    "either": tuple(Way(("a", "b"), (lambda i, v: 4 * v["a"] + 6 * v["b"] == i[0],), r) for r in (lambda _, v: v["a"], lambda _, v: v["b"])),
    "split": (Way(("a",), (lambda i, v: 5 * v["a"] == i[0],), lambda _, v: v["a"]), Way(("a",), (lambda i, v: 7 * v["a"] == i[0],), lambda _, v: v["a"])),
    "maxF": tuple(
        Way(("a", "b"), (lambda i, v: v["a"] <= i[0], lambda i, v: v["b"] <= i[1], g), r)
        for g, r in ((lambda _, v: v["b"] <= v["a"], lambda _, v: v["a"]), (lambda _, v: v["a"] <= v["b"], lambda _, v: v["b"]))
    ),
    "readTwice": (read_twice(0), read_twice(1)),
}
OLD["sides"] = OLD["sidesBare"] = (
    Way(("a", "b"), (lambda i, v: i[0] <= v["a"], lambda i, v: v["a"] <= i[1]), lambda _, v: v["a"]),
    Way(("a", "b"), (lambda _, v: v["a"] <= v["b"], lambda _, v: v["b"] + 1 <= v["a"]), lambda _, v: v["b"]),
)
OLD["unreadSide"] = (OLD["sides"][0], Way(("a", "b"), (lambda i, v: i[0] <= v["b"], lambda i, v: v["b"] <= i[1]), lambda _, v: v["b"] - 1 if v["b"] else v["a"]))

LARGE = 10**9
"""From here on trying all small numbers says nothing, and the truth is known by hand."""


def small(w: Way, most: int) -> Iterator[Named]:
    return (dict(zip(w.names, x, strict=True)) for x in itertools.product(range(most + 1), repeat=len(w.names)))


def results(ways: tuple[Way, ...], i: Numbers, most: int = 24) -> set[int]:
    """The results at numbers up to `most`."""
    return {w.result(i, v) for w in ways for v in small(w, most) if all(g(i, v) for g in w.guards)}


# The answers by hand agree with all small numbers.
for _name, _q in HELD.items():
    for _i, _values in _q.values.items():
        if _i[0] < LARGE:
            _found = results(_q.ways, _i, 24 if len(_q.ways[0].names) < 4 else 9)
            assert all((n in _found) == yes for n, yes in _values.items()), (_name, _i, _values)


# The requests


@dataclass(frozen=True)
class Asked:
    request: Any
    ways: tuple[Way, ...]
    inputs: Numbers
    value: int
    truth: bool


ANY = re.compile(r"(.*)\.replyAny \(Request\.any \((.*)\)\) (.*)", re.DOTALL)


def displayed() -> list[tuple[Any, int | None]]:
    """Step M178A's 74 requests, each with the number that `#logic_neg_find` displays for it."""
    text = {(r["set"], r["request"]): r["text"] for r in M143.load(HERE.parent / "m178a" / "data" / "time.jsonl") if r["way"] == "now"}
    found = {k: re.search(r"^has a result: (\d+)", t, re.MULTILINE) for k, t in text.items()}
    return [(r, int(m[1]) if (m := found[r.group, r.key]) else None) for r in M178A.requests()]


def back() -> list[Asked]:
    """**Each displayed number, asked back, and the next one.** Where no number was displayed, the first input's number is asked for. The two requests about `cs` have no displayed number, and their inputs aren't written in the request."""
    out = []
    for r, shown in displayed():
        m = ANY.fullmatch(r.term)
        if m is None:
            assert "cs.any" in r.key and shown is None, r.key
            continue
        name = m[1]
        ways, i = OLD[name], tuple(int(x) for x in re.findall(r"\d+", m[2].split(".input", 1)[1]))
        # No unknown of these queries has to be larger than this for a result up to 13, but for `wall`, `walls` and the traps, where larger ones can't help either.
        found = {shown} if i[0] >= LARGE else results(ways, i)
        assert shown is None or shown in found, (r.key, shown)
        for n in [i[0]] if shown is None else [shown, shown + 1]:
            truth = n in found if i[0] < LARGE else n % 2 == 0 and n >= i[0] // 2
            out.append(Asked(M174.M163.M154.Request(r.group, f"{r.key} {n}", f"{name}.reply (Request.value ({m[2]}) (.ofNat {n})) {m[3]}", r.scope, r.module, name, i), ways, i, n, truth))
    return out


def held() -> list[Asked]:
    scope = ("open M179.Held Cleap.Bridge.NegTable",)
    out = []
    for name, q in HELD.items():
        for i, values in q.values.items():
            for n, truth in values.items():
                term = f"{name}.reply (Request.value ({name}.input {' '.join(map(str, i))}) (.ofNat {n})) {M178A.RUN.format(name)}"
                out.append(Asked(M174.M163.M154.Request("held", f"{name}({', '.join(map(str, i))}) {n}", term, scope, "HeldChoice", name, i), q.ways, i, n, truth))
    return out


def everything() -> list[Asked]:
    return [*back(), *held()]


# The runs


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    rs, ways = [x.request for x in everything()], list(WAYS)
    turns = [(rs[0], ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place([f"m143_time {M143.quoted(f'{w}|{r.group}|{r.key}')} {WAYS[w]} {r.term}" for w in ws]) for r, ws in turns)
    said = M143.rows(M170A.lean(out, f"time-{repeat}", [r.module for r in rs], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in said[len(ways) :]:
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "text": m["text"]})
    M143.write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(rs)} requests, {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


def asked(out: Path) -> None:
    rs = list(M170A.requests().items())
    jobs = M170A.JOBS

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::jobs]
        said = M170A.lean(out, f"asked-{k}", [r.module for _, r in part], "".join(r.at_place([f"m143_time {M143.quoted(key)} #m179_find {r.term}"]) for key, r in part))
        got = {r["key"]: r["said"] for r in M143.rows(said, "TIME")}
        assert set(got) == {key for key, _ in part}, f"asked-{k}: see its log"
        return [{"key": key, "text": got[key][0]["text"], "value": ".reply (" in r.term} for key, r in part]

    with ThreadPoolExecutor(jobs) as pool:
        M143.write(out / "asked.jsonl", [r for part in pool.map(one, range(jobs)) for r in part])


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("asked", "sweep")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# A reply, read from its text as a person reads it


def conflict_right(x: Asked, w: Way, lines: list[str]) -> bool:
    """Each displayed line follows from the alternative's guard with that number, or from the value. Together they fail, on all numbers up to 8."""
    shown: list[tuple[Callable[[Numbers, Named], bool], str]] = []
    for line in lines:
        m = re.fullmatch(r"  (?:guard (\d+)|the requested value): (.*)", line)
        assert m, line
        if m[1] and int(m[1]) > len(w.guards):
            return False
        shown.append((w.guards[int(m[1]) - 1] if m[1] else (lambda i, v: w.result(i, v) == x.value), m[2]))
    vs = list(small(w, 8))
    return bool(shown) and all(M163.compared(t, v) for g, t in shown for v in vs if g(x.inputs, v)) and not any(all(M163.compared(t, v) for _, t in shown) for v in vs)


def right(x: Asked, text: str) -> bool:
    """Whether a reply of the search is right about the query, with each number under the name and the alternative that the text gives to it."""
    k = len(x.ways)
    first, *rest = text.splitlines()
    if m := re.fullmatch(r"has a result: (\d+)(?:, by alternative (\d+) of (\d+))?, with (.*)", first):
        if k > 1 and m[3] != str(k):
            return False
        w = x.ways[int(m[2] or 1) - 1]
        v = {n: int(y) for n, y in (p.split(" = ") for p in re.split(r", | and ", m[4]))}
        return int(m[1]) == x.value and set(v) == set(w.names) and all(g(x.inputs, v) for g in w.guards) and w.result(x.inputs, v) == x.value
    assert first.startswith(("this value is excluded", "undecided by the fast search")), first
    if k == 1:
        return conflict_right(x, x.ways[0], [y for y in rest if y.startswith("  ")])
    parts: dict[int, list[str] | None] = {}
    last = 0
    for line in rest:
        if m := re.match(r"alternative (\d+) of (\d+)(, since these| hasn't this value| is open)", line):
            assert int(m[2]) == k
            last = int(m[1])
            parts[last] = None if m[3] == " is open" else []
        elif line.startswith("  "):
            now = parts[last]
            assert now is not None
            now.append(line)
    whole = all(p is not None for p in parts.values())
    return sorted(parts) == list(range(1, k + 1)) and whole == first.startswith("this value") and all(conflict_right(x, x.ways[j - 1], p) for j, p in parts.items() if p is not None)


# The tables

by_search, spoken = M178A.by_search, M178A.spoken


def times(out: Path) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    for k, ws in by.items():
        assert all(len({x["text"] for x in xs}) == 1 for xs in ws.values()), f"two texts: {k}"
    text = {k: {w: xs[0]["text"] for w, xs in ws.items()} for k, ws in by.items()}
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ws.items()} for k, ws in by.items()}
    worst = {k: max((x["us"] - y["us"]) / 1000 for x, y in zip(ws["now"], ws["before"], strict=True)) for k, ws in by.items()}
    wanted = {(x.request.group, x.request.key): x for x in everything()}
    assert by.keys() == wanted.keys()
    faults: list[tuple[Any, ...]] = []
    read = 0
    kinds: dict[tuple[str, str], list[tuple[str, str]]] = defaultdict(list)
    for key, x in wanted.items():
        was, now = (spoken(text[key][w]) for w in ("before", "now"))
        truth = "yes" if x.truth else "no"
        if was not in ("open", truth) or now not in ("open", truth) or (was != "open" and now == "open"):
            faults.append((key, truth, was, now))
        fast = text[key]["now"].split("asked the query's table")[0].strip()
        if fast:
            read += 1
            if not right(x, fast):
                faults.append((key, fast))
        kinds["open" if was == "open" else "table" if not by_search(text[key]["before"]) else "search", "open" if now == "open" else "table" if not by_search(text[key]["now"]) else "search"].append(
            key
        )
    print(f"## Queries with choices, asked for a value: {len(by)} requests, medians of {len({r['repeat'] for r in runs})}\n")
    print(f"wrong, lost or with a wrong text: {len(faults)} {faults or ''}\nreplies read from their text alone, and right: {read if not faults else 'see above'}")
    print("\nby what the request was answered, before to now, and the number of requests:")
    for (a, b), ks in sorted(kinds.items()):
        print(f"  {a} to {b}: {len(ks)}" + (f"  ({'; '.join(k for _, k in ks)})" if b != "search" else ""))
    shown = {(r.group, f"{r.key} {n}") for r, n in displayed() if n is not None}
    print(f"\ndisplayed numbers asked back: {len(shown)}; accepted before {sum(spoken(text[k]['before']) == 'yes' for k in shown)}, now {sum(spoken(text[k]['now']) == 'yes' for k in shown)}")
    print(f"\nset | requests | answered: before | now | s: {' | '.join(WAYS)} | kilo-heartbeats: before | now")
    for name in [*dict.fromkeys(g for g, _ in by), "all"]:
        keys = [k for k in by if name in (k[0], "all")]
        done = [sum(spoken(text[k][w]) != "open" for k in keys) for w in ("before", "now")]
        print(
            f"{name} | {len(keys)} | {done[0]} | {done[1]} | {' | '.join(f'{sum(mid[k][w][0] for k in keys) / 1000:.1f}' for w in WAYS)} | {' | '.join(f'{sum(mid[k][w][1] for k in keys):.0f}' for w in ('before', 'now'))}"
        )
    slower = sorted(((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by), reverse=True)
    print(f"\nmore than {SLOWER} ms slower: " + ("; ".join(f"{s} {k} {d:.0f} ms" for d, (s, k) in slower if d > SLOWER) or "none"))
    print("the largest losses, ms before and now: " + "; ".join(f"{s} {k}: {mid[s, k]['before'][0]:.0f}, {mid[s, k]['now'][0]:.0f}" for _, (s, k) in slower[:8]))
    print(f"the largest loss of one pair of runs: {max(worst.values()):.0f} ms, {max(worst, key=lambda k: worst[k])}")
    print("\neach request: truth; before, now; ms before, now, before again; kilo-heartbeats before, now")
    for k, v in mid.items():
        print(
            f"  {k[0]} {k[1]}: {'yes' if wanted[k].truth else 'no'}; {spoken(text[k]['before'])}, {spoken(text[k]['now'])}; {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}"
        )


def same_requests(out: Path) -> None:
    old = {r["key"]: r["text"] for r in M143.load(HERE.parent / "m178a" / "data" / "asked.jsonl")}
    rs = M143.load(out / "asked.jsonl")
    assert old.keys() == {r["key"] for r in rs}
    changed = [r for r in rs if r["text"] != old[r["key"]]]
    print(f"\n## Steps M170's and M174's {len(rs)} requests, {sum(r['value'] for r in rs)} of them for a value\n\nthe same text as step M178A recorded: {len(rs) - len(changed)}")
    print(
        f"for a value, answered by the search before: {sum(r['value'] and by_search(old[r['key']]) for r in rs)}, and with the same text now: {sum(r['value'] and by_search(old[r['key']]) and r['text'] == old[r['key']] for r in rs)}"
    )
    for r in changed:
        print(f"  {r['key']}: {spoken(old[r['key']])}, now {spoken(r['text'])} ({'search' if by_search(r['text']) else 'table'})")


def swept(out: Path) -> None:
    by: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for r in M143.load(out / "sweep.jsonl"):
        by[r["key"]][r["side"]] = r
    pairs = [(k, M174.said(v["before"]), M174.said(v["now"]).replace("#m179_find: ", "#logic_neg_find: ")) for k, v in by.items()]
    changed = [(k, a, b) for k, a, b in pairs if a != b]
    lost = [k for k, a, b in changed if spoken(a) != "open" and spoken(b) != spoken(a)]
    beats = [sum(v[w]["beats"] for v in by.values()) for w in ("before", "now")]
    more = sorted(((v["now"]["beats"] - v["before"]["beats"], k) for k, v in by.items()), reverse=True)
    print(f"\n## Step M143A's {len(by)} recorded requests\n\nthe same reply {len(pairs) - len(changed)}; lost or turned round {len(lost)} {lost}; heartbeats {100 * (beats[1] / beats[0] - 1):+.1f}%")
    print("the most kilo-heartbeats more: " + "; ".join(f"{k} {d}" for d, k in more[:4]))
    print(
        "by what: "
        + "; ".join(
            f"{a} ({x}) to {b} ({y}): {n}"
            for (a, x, b, y), n in Counter((spoken(a), "search" if by_search(a) else "table", spoken(b), "search" if by_search(b) else "table") for _, a, b in changed).items()
        )
    )
    print("  " + "; ".join(key for key, _, _ in changed))


def tables(out: Path) -> None:
    times(out)
    same_requests(out)
    swept(out)


def main(args: list[str]) -> None:
    match args:
        case [("asked" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": asked, "sweep": M170A.sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
