#!/usr/bin/env python3
"""Step M170: requested values by coefficients. PROTOCOL.md has the rules.

    python3 scripts/m170/measure.py typed DIR         # what is answered in each way, as data; three processes
    python3 scripts/m170/measure.py judge DIR         # evidence put to other requests, and changed evidence; three processes
    python3 scripts/m170/measure.py time DIR REPEAT   # the commands timed, one process; REPEAT is 0, 1 or 2
    python3 scripts/m170/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m170/measure.py tables DIR        # the tables of the report; DIR may be scripts/m170/data

First `lake build` here. `typed` comes first, since `judge` reads its file. Step M164's 572 requests, its reading of names and its judge in Python are those of `scripts/m164/measure.py`; the queries of steps M154 and M163 are
those of `scripts/m163/measure.py`."""

from __future__ import annotations

import importlib.util
import itertools
import json
import lzma
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from math import ceil
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
PLACES = ("fallback", "second", "every")
WAYS = {"find": "#logic_neg_find", **{p: f"#m170_{p}" for p in PLACES}, "find again": "#logic_neg_find"}
JOBS = 3
Numbers = tuple[int, ...]


def step(name: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{name}_measure", HERE.parent / name / "measure.py")
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


M163, M164 = step("m163"), step("m164")
M143 = M164.M143
Query = M164.Query

# Step M164's reader of names, with step M163's quoted ones.
M164.NAME = r"(?:«[^»]+»|[^\W\d][\w#]*)"
M164.TERM = M163.TERM

ANY, NAMES, BACK = "M154.HeldAny", "M163.HeldNames", "M170.HeldBack"
# For each of step M163's queries: the inputs, and a number that no unknown exceeds there.
RANGES: dict[str, tuple[str, tuple[Numbers, ...], int]] = {
    "trio": (ANY, ((0, 0), (2, 2), (3, 2), (4, 9)), 9),
    "packs": (ANY, ((31, 3), (31, 2), (29, 9), (47, 5), (47, 4), (60, 4), (60, 3)), 10),
    "week": (ANY, ((0, 0, 0), (12, 28, 8), (12, 27, 8), (13, 31, 8), (13, 30, 8), (12, 28, 1), (9, 23, 1)), 8),
    "steps": (ANY, ((0, 0), (0, 1), (3, 11), (3, 10), (8, 40)), 40),
    "tiers": (NAMES, ((10, 2), (5, 2), (4, 2), (1, 0), (0, 0)), 10),
    "shades": (NAMES, ((3, 11), (3, 10), (0, 3), (0, 2)), 11),
    "turns": (NAMES, ((5, 9), (5, 8), (0, 0), (40, 45), (40, 44)), 45),
    "quoted": (NAMES, ((3, 17), (3, 16), (0, 5), (0, 4)), 17),
    "spare": (NAMES, ((5, 4), (7, 4), (0, 1), (0, 2)), 4),
}
FRESH = {
    "ladder": Query(
        BACK,
        ("t", "t#2"),
        (lambda i, v: i[0] <= 2 * v["t"], lambda i, v: 4 * v["t"] + v["t#2"] <= i[1], lambda _, v: 1 <= v["t#2"]),
        (lambda _, v: 4 * v["t"] + v["t#2"] + 1,),
        ((0, 0), (0, 3), (3, 9), (3, 8), (10, 26)),
        26,
    ),
    "fixed": Query(BACK, ("b", "a"), (lambda i, v: v["a"] + v["b"] == i[0], lambda _, v: v["a"] <= v["b"]), (lambda _, v: v["a"] + v["b"] + 1,), ((0,), (1,), (8,), (31,)), 31),
    "tariff": Query(BACK, ("a",), (lambda i, v: 3 * i[0] + 5 * v["a"] <= i[1],), (lambda i, v: 3 * i[0] + 5 * v["a"],), ((0, 0), (2, 5), (2, 6), (4, 33), (7, 60)), 12),
}
# Whole boxes. There is a result `n` exactly when nothing is left over (`k` is 0) and `n` is at least `p`, since any number is a total here.
WHOLE: dict[str, tuple[str, tuple[Numbers, ...]]] = {
    "boxes": (ANY, ((5, 0), (0, 1), (5, 1), (5, 2), (5, 7), (50, 3))),
    "crates": (NAMES, ((5, 0), (5, 1), (9, 4))),
    "trays": (NAMES, ((5, 0), (5, 1), (12, 7))),
}
FINITE = {name: Query(place, M163.QUERIES[name].names, M163.QUERIES[name].guards, (M163.QUERIES[name].result,), inputs, most) for name, (place, inputs, most) in RANGES.items()} | FRESH
LARGE = 10**30


def displayed() -> dict[str, int]:
    """The number that `#logic_neg_find` displays for any result, for each of step M163's requests that has one (step M163A's records)."""
    text = lzma.decompress((HERE.parent / "m163a" / "data" / "time.jsonl.xz").read_bytes()).decode()
    rs = [json.loads(x) for x in text.splitlines()]
    return {r["request"]: int(m[1]) for r in rs if r["way"] == "now" and (m := re.match(r"has a result: (\d+), with", r["text"]))}


def plain(i: Numbers) -> str:
    return "(" + ", ".join(map(str, i)) + ("," if len(i) == 1 else "") + ")"


def back() -> list[Any]:
    """Step M163's queries and this step's, now asked for values."""
    shown = displayed()
    asked: list[tuple[str, str, Numbers, dict[int, bool]]] = []
    for name, q in FINITE.items():
        for i in q.inputs:
            found = M164.results(q, i)
            wanted = {n: n in found for n in M143.values(found)}
            if (n := shown.get(name + plain(i))) is not None:
                assert n in found, (name, i, n)
                wanted[n] = True
            asked.append((name, q.place, i, wanted))
    for name, (place, inputs) in WHOLE.items():
        asked += [(name, place, i, {n: i[1] == 0 and n >= i[0] for n in sorted({0, max(i[0] - 1, 0), i[0], i[0] + 7})}) for i in inputs]
    asked.append(("trio", ANY, (LARGE, LARGE), {3 * LARGE: True, 3 * LARGE - 1: False, 3 * LARGE + 1: False}))
    asked.append(("evens", ANY, (LARGE,), {LARGE: True, LARGE + 1: False, LARGE + 4: True, LARGE - 2: False}))
    old = {r.key for r in M164.named()}
    out = []
    for name, place, i, wanted in asked:
        full = f"{place}.{name}"
        for n, right in sorted(wanted.items()):
            key = f"{name}{i} {n}"
            if key not in old:
                term = f"{full}.reply (Request.value ({full}.input {' '.join(map(str, i))}) (.ofNat {n})) {M143.RUN}"
                out.append(M143.Request("back", key, term, ("open Cleap.Bridge.NegTable",), place.split(".")[1], full, right))
    return out


def everything() -> list[Any]:
    return [*M164.everything(), *back()]


def nine() -> list[Any]:
    """Step M163A's nine slower requests as they were, for any result."""
    out = []
    for name, (place, inputs) in WHOLE.items():
        full = f"{place}.{name}"
        out += [
            M143.Request("nine", f"{name}{i}", f"{full}.replyAny (Request.any ({full}.input {i[0]} {i[1]})) {M143.RUN}", ("open Cleap.Bridge.NegTable",), place.split(".")[1], full, False)
            for i in inputs
            if i[1]
        ]
    return out


def query(name: str) -> Any:
    """A query with the reading of step M164's harness."""
    if name in FINITE:
        return FINITE[name]
    place = WHOLE[name][0] if name in WHOLE else ANY
    q = M163.QUERIES[name]
    return Query(place, q.names, q.guards, (q.result,), (), 0)


# Step M164's own requests, before its table of queries grows.
SET_NAMED = M164.named()
M164.named = lambda: SET_NAMED

# So step M164's functions find them by their names. Its own statement of a query stays, and the two agree where both exist.
for _name in [*FINITE, *WHOLE]:
    _new = query(_name)
    if _name in M164.QUERIES:
        _old = M164.QUERIES[_name]
        assert _old.names == _new.names
        for _i in _old.inputs:
            for _v in M164.small(_old, 5):
                assert all(g(_i, _v) for g in _old.guards) == all(g(_i, _v) for g in _new.guards) and _old.results[0](_i, _v) == _new.results[0](_i, _v)
    else:
        M164.QUERIES[_name] = _new


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Back\n" + "".join(f"import {x}\n" for x in sorted(set(modules))) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def typed(out: Path) -> None:
    rs = everything()

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"typed-{k}", [r.module for r in part], "".join(r.at_place([f"m170_typed {M143.quoted(r.key)} {r.term}"]) for r in part))
        got = {r["key"]: r for r in M143.rows(said, "TYPED")}
        assert set(got) == {r.key for r in part}, f"typed-{k}: see its log"
        return [{"set": r.group, "query": r.query, "truth": r.truth, **got[r.key]} for r in part]

    with ThreadPoolExecutor(JOBS) as pool:
        M143.write(out / "typed.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def judge(out: Path) -> None:
    """The answers to `back`, those of one query together. Numbers above a million aren't put to other requests, as Python tries small numbers only."""
    answered = {r["key"] for r in M143.load(out / "typed.jsonl") if r["set"] == "back" and "direct" in r["every"] and str(LARGE)[:12] not in r["key"]}
    groups: dict[str, list[Any]] = {}
    for r in back():
        if r.key in answered:
            groups.setdefault(r.query, []).append(r)
    jobs = sorted(groups.items(), key=lambda g: -len(g[1]))

    def one(k: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        part = jobs[k::JOBS]
        said = lean(out, f"judge-{k}", [g[0].module for _, g in part], "".join(g[0].at_place([f'm170_judge "{q}" [{", ".join(r.term for r in g)}]']) for q, g in part))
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
    rs += [r for r in M143.ada() if r.key in ("7 hours, times 1", "9 hours, times 1")] + M164.named() + back() + nine()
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


# The tables


def answers(rs: list[dict[str, Any]]) -> None:
    ways = ("find", *PLACES)
    said: Callable[[dict[str, Any]], str] = M164.said
    print(f"## Verdicts\n\nset | requests | by the search: {' | '.join(ways)} | answered at all: {' | '.join(ways)}")
    for name in [*dict.fromkeys(r["set"] for r in rs), ""]:
        part = [r for r in rs if name in ("", r["set"])]
        print(" | ".join(map(str, [name or "all", len(part), *(sum("direct" in r[w] for r in part) for w in ways), *(sum(said(r[w]) != "open" for r in part) for w in ways)])))
    for place in PLACES:
        count: Counter[str] = Counter()
        other = []
        for r in rs:
            f, p = r["find"], r[place]
            assert r["truth"] is None or {said(f), said(p)} <= {"open", "yes" if r["truth"] else "no"}, f"wrong: {r['key']}"
            assert said(f) in ("open", said(p)), f"lost or changed: {r['key']}"
            if "direct" in f:
                assert "direct" in p, f"left to the table now: {r['key']}"
                count["answered by the search today"] += 1
                a, b = f["direct"], p["direct"]
                for what in ("us", "result", "rows", "derivation", "names", "value"):
                    count[f"other {what}"] += a.get(what) != b.get(what)
                count["another text"] += f["text"] != p["text"]
                if f != p:
                    other.append(f"{r['set']} {r['key']}\n    {f['text']!r}\n    {p['text']!r}")
            elif "direct" in p:
                count["new by the search"] += 1
                count["of these, open today"] += said(f) == "open"
            else:
                count["left to the table"] += 1
                count["of these, with another reply"] += f != p
        print(f"\n`{place}`: no wrong verdict, none lost, none changed; " + ", ".join(f"{k}: {n}" for k, n in count.items()))
        if other:
            print("  other replies, today's and the new one:", *other, sep="\n  ")
    seen = Counter((r["every"]["why"].split(".")[-1].rstrip(")"), r["set"]) for r in rs if "direct" not in r["every"])
    print("\nleft to the table by `every`: " + ", ".join(f"{k} in {s}: {n}" for (k, s), n in seen.items()))
    same = sum(r["fallback"] == r["second"] == r["every"] for r in rs if "direct" not in r["find"])
    print(f"the three places give the same reply to {same} of {sum('direct' not in r['find'] for r in rs)} requests that the search doesn't answer today")
    shown = displayed()
    keys = {r["key"]: r for r in rs}
    returned = [keys[k] for request, n in shown.items() if (k := f"{request} {n}") in keys]
    assert all(said(r[p]) == "yes" for r in returned for p in PLACES)
    print(f"numbers that are displayed for any result and asked back: {len(returned)}; answered today {sum(said(r['find']) == 'yes' for r in returned)}, in each place {len(returned)}")


def names(rs: list[dict[str, Any]]) -> None:
    print("\n## Names in the replies of `every` to `back` and `named`\n\nquery | replies | right | two names exchanged | noticed")
    for name in M164.QUERIES:
        part = [r for r in rs if r["set"] in ("back", "named") and r["key"].startswith(f"{name}(") and "direct" in r["every"]]
        swaps = noticed = 0
        for r in part:
            q, i, n = M164.asked(r["key"])
            text = r["every"]["text"]
            assert text == r["fallback"]["text"] == r["second"]["text"]
            assert M164.text_right(q, i, n, text), f"WRONG NAMES: {r['key']}: {text}"
            for a, b in itertools.combinations(q.names, 2):
                if (other := M164.exchanged(text, a, b)) != text:
                    swaps += 1
                    noticed += not M164.text_right(q, i, n, other)
        if part:
            print(f"{name} | {len(part)} | {len(part)} | {swaps} | {noticed}")


def times(out: Path, rs: list[dict[str, Any]]) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    direct = {w: {(r["set"], r["key"]) for r in rs if "direct" in r[w]} for w in ("find", *PLACES)}
    groups = {n: [v for (s, _), v in mid.items() if s == n] for n in dict.fromkeys(s for s, _ in mid)}
    groups["answered by the search today"] = [v for k, v in mid.items() if k in direct["find"]]
    groups["new by the search"] = [v for k, v in mid.items() if k in direct["every"] - direct["find"]]
    groups["left to the table"] = [v for k, v in mid.items() if k not in direct["every"] and k[0] != "nine"]
    print(f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nset | requests | way | median ms | 90% | most | sum s | against `find` | sum of kilo-heartbeats | against `find`")
    for name, part in groups.items():
        base = [sum(v["find"][j] for v in part) for j in (0, 1)]
        for w in WAYS:
            xs = sorted(v[w][0] for v in part)
            beats = sum(v[w][1] for v in part)
            print(
                f"{name} | {len(part)} | {w} | {statistics.median(xs):.0f} | {xs[ceil(0.9 * len(xs)) - 1]:.0f} | {xs[-1]:.0f} | {sum(xs) / 1000:.1f} | {100 * (sum(xs) / base[0] - 1):+.1f}% | {beats:.0f} | {100 * (beats / base[1] - 1):+.1f}%"
            )
    for place in PLACES:
        for word, sign in (("above", 1), ("below", -1)):
            part2 = [(k, v) for k, v in mid.items() if sign * (v[place][0] - v["find"][0]) > 100]
            print(f"\n`{place}`, more than 100 ms {word} `find`: {len(part2)}", *(f"{s} {k}: {v['find'][0]:.0f}, {v[place][0]:.0f}, again {v['find again'][0]:.0f}" for (s, k), v in part2), sep="\n  ")
    print(f"\neach request: ms {', '.join(WAYS)}; kilo-heartbeats {', '.join(('find', *PLACES))}")
    for (s, k), v in mid.items():
        print(f"  {s} {k}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {', '.join(f'{v[w][1]:.0f}' for w in ('find', *PLACES))}")


def tables(out: Path) -> None:
    rs = M143.load(out / "typed.jsonl")
    answers(rs)
    names(rs)
    M164.verdicts(out)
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
