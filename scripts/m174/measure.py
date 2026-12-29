#!/usr/bin/env python3
"""Step M174: each row divided before the search. PROTOCOL.md has the rules.

    python3 scripts/m174/measure.py trace DIR         # what stops the search, and what it says with a larger allowance
    python3 scripts/m174/measure.py typed DIR         # what is answered in each way, as data; three processes
    python3 scripts/m174/measure.py sweep DIR         # step M143A's 941 recorded requests in each way, once; three processes
    python3 scripts/m174/measure.py time DIR REPEAT   # the commands timed, one process; REPEAT is 0 to 4
    python3 scripts/m174/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m174/measure.py tables DIR        # the tables of the report; DIR may be scripts/m174/data

First `lake build` here. The form of a request, the clock and the reading of names are those of steps M143 and M163, and step M143A's program writes the files of the sweep."""

from __future__ import annotations

import importlib.util
import json
import lzma
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
VARIANTS = ("first", "after")
WAYS = {"find": "#logic_neg_find", "first": "#m174_first", "after": "#m174_after", "find again": "#logic_neg_find"}
JOBS = 3
Numbers = tuple[int, ...]
Named = dict[str, int]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M163 = load("m163_measure", HERE.parent / "m163" / "measure.py")
M154 = M163.M154
M143 = load("m143_measure", HERE.parent / "m143" / "measure.py")
Query = M163.Query

ANY, NAMES, GAPS = "M154.HeldAny", "M163.HeldNames", "M174.HeldGaps"


def over(a: int, b: int) -> int:
    """`a / b` rounded up."""
    return -(-a // b)


Truth = Callable[[Numbers], bool]
WHOLE: Truth = lambda i: i[1] == 0
# Whole boxes with a rest: step M163A's nine, and nearby inputs with nothing left over.
BOXES: dict[str, tuple[str, tuple[Numbers, ...]]] = {
    "boxes": (ANY, ((0, 1), (5, 1), (5, 2), (5, 7), (50, 3), (0, 0), (5, 0), (50, 0), (5, 1999))),
    "crates": (NAMES, ((5, 1), (9, 4), (5, 0), (9, 0), (5, 1199))),
    "trays": (NAMES, ((5, 1), (12, 7), (5, 0), (12, 0), (5, 2999))),
}
NINE = ("boxes(0, 1)", "boxes(5, 1)", "boxes(5, 2)", "boxes(5, 7)", "boxes(50, 3)", "crates(5, 1)", "crates(9, 4)", "trays(5, 1)", "trays(12, 7)")
# Held out. The truth is a formula, since the numbers are too large to try all of them.
HELD: dict[str, tuple[Any, Truth, tuple[Numbers, ...]]] = {
    "pallets": (
        Query(
            ("y", "b", "a"),
            (lambda i, v: 900 * (v["a"] + 2 * v["b"]) + i[0] <= 900 * v["y"], lambda i, v: 1350 * v["y"] <= 1350 * (v["a"] + 2 * v["b"]) + i[1]),
            lambda _, v: v["y"],
        ),
        lambda i: over(i[0], 900) <= i[1] // 1350,
        ((0, 0), (0, 1349), (1, 1349), (900, 1350), (901, 1350), (901, 2699), (901, 2700)),
    ),
    "invoice": (
        Query(("a", "b"), (lambda i, v: 1500 * v["a"] + 2100 * v["b"] == i[0],), lambda _, v: v["a"] + v["b"]),
        lambda i: any(1500 * a + 2100 * b == i[0] for a in range(30) for b in range(30)),
        ((3600,), (3601,), (3900,), (9000,), (9150,), (600,)),
    ),
    "shelves": (
        Query(
            ("t", "a", "u"),
            (
                lambda i, v: 1700 * v["a"] + i[0] <= 1700 * v["t"],
                lambda _, v: 1700 * v["t"] <= 1700 * v["a"] + 1699,
                lambda i, v: 2600 * v["a"] + i[1] <= 2600 * v["u"],
                lambda _, v: 2600 * v["u"] <= 2600 * v["a"] + 2599,
            ),
            lambda _, v: v["t"] + v["u"],
        ),
        lambda i: i == (0, 0),
        ((0, 0), (0, 1), (1, 0), (40, 40)),
    ),
    "dozens": (Query(("t", "a"), (lambda i, v: 12 * v["a"] + i[0] <= 12 * v["t"], lambda _, v: 12 * v["t"] <= 12 * v["a"] + 11), lambda _, v: v["t"]), lambda i: i[0] == 0, ((0,), (1,), (11,))),
    "carried": (
        Query(("x", "a", "b"), (lambda _, v: v["x"] == 2000 * v["a"], lambda i, v: v["x"] == 2000 * v["b"] + i[0]), lambda _, v: v["x"]),
        lambda i: i[0] % 2000 == 0,
        ((0,), (1,), (1000,), (2000,)),
    ),
    "loose": (
        Query(
            ("t", "a", "r"),
            (lambda i, v: 2000 * v["a"] + v["r"] + i[0] <= 2000 * v["t"], lambda i, v: 2000 * v["t"] <= 2000 * v["a"] + i[1], lambda _, v: 1 <= v["r"]),
            lambda _, v: v["t"],
        ),
        lambda i: i[0] + 1 <= i[1] // 2000 * 2000,
        ((0, 1999), (0, 2000), (1999, 2000), (2000, 2000), (7, 1999)),
    ),
}
QUERIES = {name: M163.QUERIES[name] for name in BOXES} | {name: q for name, (q, _, _) in HELD.items()}
VALUES = {("invoice", (3600,), 2): True, ("invoice", (3600,), 3): False, ("invoice", (3601,), 2): False, ("dozens", (0,), 4): True, ("dozens", (1,), 4): False}


def plain(name: str, i: Numbers) -> str:
    return name + "(" + ", ".join(map(str, i)) + ("," if len(i) == 1 else "") + ")"


def gaps() -> list[Any]:
    """The nine, their neighbours, and the held-out ones."""
    asked = [("nine" if plain(name, i) in NINE else "near", name, place, i, WHOLE(i)) for name, (place, inputs) in BOXES.items() for i in inputs]
    asked += [("held", name, GAPS, i, truth(i)) for name, (_, truth, inputs) in HELD.items() for i in inputs]
    scope = ("open Cleap.Bridge.NegTable",)
    out = []
    for kind, name, place, i, right in asked:
        q = f"{place}.{name}"
        out.append(M154.Request(kind, plain(name, i), f"{q}.replyAny (Request.any ({q}.input {' '.join(map(str, i))})) {M154.RUN}", scope, place.split(".")[1], name, i, right))
    for (name, i, n), right in VALUES.items():
        q = f"{GAPS}.{name}"
        out.append(M154.Request("value", f"{plain(name, i)} {n}", f"{q}.reply (Request.value ({q}.input {' '.join(map(str, i))}) (.ofNat {n})) {M154.RUN}", scope, "HeldGaps", name, i, right))
    return out


def everything() -> list[Any]:
    """Step M163's 93 requests too, of which twelve are among those above."""
    new = gaps()
    keys = {r.key for r in new}
    return new + [r for r in M163.everything() if r.key not in keys]


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Gap\n" + "".join(f"import {x}\n" for x in sorted({"HeldAny", "HeldNames", *modules})) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def trace(out: Path) -> None:
    rs = gaps()
    said = lean(out, "trace", [r.module for r in rs], "".join(r.at_place([f"m174_trace {M143.quoted(r.key)} {r.term}"]) for r in rs))
    got = {r["key"]: r for r in M143.rows(said, "TRACE")}
    assert set(got) == {r.key for r in rs}, "trace: see its log"
    M143.write(out / "trace.jsonl", [{"set": r.group, "truth": r.truth, **got[r.key]} for r in rs])


def typed(out: Path) -> None:
    rs = everything()

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"typed-{k}", [r.module for r in part], "".join(r.at_place([f"m174_typed {M143.quoted(r.key)} {r.term}"]) for r in part))
        got = {r["key"]: r for r in M143.rows(said, "TYPED")}
        assert set(got) == {r.key for r in part}, f"typed-{k}: see its log"
        return [{"set": r.group, "query": r.query, "inputs": r.inputs, "truth": r.truth, **got[r.key]} for r in part]

    with ThreadPoolExecutor(JOBS) as pool:
        M143.write(out / "typed.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def sweep(out: Path) -> None:
    old = HERE.parent / "m143a"
    make, run = load("make", old / "make.py"), load("run", old / "run.py")
    make.FIND = ("now", *VARIANTS)
    if not (out / "sweep").exists():
        make.main(["sweep", str(out)])
    run.HERE = HERE
    run.main(str(out / "sweep"), str(JOBS), "1")
    lines = [x for p in sorted((out / "sweep").glob("*.out")) for x in p.read_text().splitlines() if x.startswith("TRIAL\t")]
    rs = [json.loads(x.removeprefix("TRIAL\t")) for x in lines]
    M143.write(out / "sweep.jsonl", [{k: r[k] for k in ("key", "side", "us", "beats", "said")} for r in rs])


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    rs, ways = everything(), list(WAYS)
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
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("trace", "typed", "sweep")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The tables


def traces(out: Path) -> None:
    print("## What stops the search\n\nset, request | answer | in the way | microseconds | with an allowance for more divisors | divided first | microseconds | after a stop")
    for r in M143.load(out / "trace.jsonl"):
        more = r["divisors"]
        least = next((d for d, x in more.items() if x["answer"] != "open"), "none")
        for x in (*more.values(), r["first"], r["after"]):
            assert x["answer"] in ("open", "yes" if r["truth"] else "no"), f"wrong: {r['key']}"
        now = more["1000"]
        print(
            f"{r['set']} {r['key']} | {now['answer']} | {'; '.join(now['barriers']) or '-'} | {now['us']} | "
            f"{'-' if least == '1000' else f'{least}: ' + (str(more[least]['us']) if least != 'none' else 'still open')} | {r['first']['answer']} | {r['first']['us']} | {r['after']['answer']}"
        )


def verdict(x: dict[str, Any]) -> str:
    return str(x["direct"]["answer"]) if "direct" in x else {"yes": "yes", "no": "no"}.get(x["table"][0], "open")


def answers(out: Path) -> None:
    rs = M143.load(out / "typed.jsonl")
    print("\n## Verdicts\n\nset | requests | by the search: find | first | after | answered at all: find | first | after")
    ways = ("find", *VARIANTS)
    for name in dict.fromkeys(r["set"] for r in rs):
        part = [r for r in rs if r["set"] == name]
        print(" | ".join(map(str, [name, len(part), *(sum("direct" in r[w] for r in part) for w in ways), *(sum(verdict(r[w]) != "open" for r in part) for w in ways)])))
    for way in VARIANTS:
        count: Counter[str] = Counter()
        other = []
        for r in rs:
            f, p = r["find"], r[way]
            assert r["truth"] is None or {verdict(f), verdict(p)} <= {"open", "yes" if r["truth"] else "no"}, f"wrong: {r['key']}"
            if verdict(f) not in ("open", verdict(p)):
                other.append(f"LOST {r['key']}")
            elif "direct" in f:
                count["answered by the search today"] += 1
                count["of these, with another text"] += f["text"] != p["text"]
                if f["text"] != p["text"]:
                    other.append(f"{r['key']}\n    {f['text']!r}\n    {p['text']!r}")
            elif "direct" in p:
                count["new by the search"] += 1
            else:
                count["left to the table"] += 1
                count["of these, with another reply"] += f != p
            if "direct" in p and r["query"] in QUERIES and r["set"] in ("nine", "near", "held"):
                assert M163.text_right(QUERIES[r["query"]], tuple(r["inputs"]), p["text"]), f"WRONG NAMES: {r['key']}: {p['text']}"
                count["names read from the text and right"] += 1
        print(f"\n`{way}`: no wrong verdict; " + ", ".join(f"{k}: {n}" for k, n in count.items()))
        if other:
            print("  other replies, today's and the new one:", *other, sep="\n  ")
    print("\nstill open: " + ", ".join(r["key"] for r in rs if verdict(r["first"]) == "open" and r["set"] in ("nine", "near", "held", "value")))


def said(r: dict[str, Any]) -> str:
    return "\n".join(m["text"] for m in r["said"])


def spoken(text: str) -> str:
    body = text.split(":\n", 1)[1] if text.startswith("asked the query's table") else text
    if body.startswith("has a result"):
        return "yes"
    return "no" if body.startswith(("no result", "this value is excluded", "excluded", "certified")) else "open"


def short(text: str) -> str:
    """A text for the table, with numbers of more than 20 digits as their first and last ones and their length."""
    return repr(re.sub(r"\d{21,}", lambda m: f"{m[0][:3]}..{m[0][-3:]}({len(m[0])} digits)", text))


def swept(out: Path) -> None:
    by: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for r in M143.load(out / "sweep.jsonl"):
        by[r["key"]][r["side"]] = r
    print(f"\n## Step M143A's {len(by)} recorded requests")
    for way in VARIANTS:
        pairs = [(k, said(v["now"]), said(v[way])) for k, v in by.items()]
        lost = [k for k, a, b in pairs if spoken(a) != "open" and spoken(b) != spoken(a)]
        new = [k for k, a, b in pairs if spoken(a) == "open" and spoken(b) != "open"]
        other = [k for k, a, b in pairs if a != b and k not in lost and k not in new]
        beats = [sum(v[w]["beats"] for v in by.values()) for w in ("now", way)]
        print(
            f"`{way}`: the same reply {sum(a == b for _, a, b in pairs)}; lost or turned round {len(lost)} {lost}; new {len(new)} {new}; another text {len(other)}; heartbeats {100 * (beats[1] / beats[0] - 1):+.2f}%"
        )
        for k, a, b in pairs:
            if k in other:
                print(f"  {k}\n    {short(a)}\n    {short(b)}")


def times(out: Path) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    typed_ = {r["key"]: r for r in M143.load(out / "typed.jsonl")}
    groups = {n: [v for (s, _), v in mid.items() if s == n] for n in dict.fromkeys(s for s, _ in mid)}
    groups["answered by the search today"] = [v for (_, k), v in mid.items() if "direct" in typed_[k]["find"]]
    groups["new by the search"] = [v for (_, k), v in mid.items() if "direct" in typed_[k]["first"] and "direct" not in typed_[k]["find"]]
    groups["left to the table"] = [v for (_, k), v in mid.items() if "direct" not in typed_[k]["first"]]
    groups["all"] = list(mid.values())
    print(f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nset | requests | s: {' | '.join(WAYS)} | kilo-heartbeats: find | first | after")
    for name, part in groups.items():
        print(f"{name} | {len(part)} | {' | '.join(f'{sum(v[w][0] for v in part) / 1000:.2f}' for w in WAYS)} | {' | '.join(f'{sum(v[w][1] for v in part):.0f}' for w in ('find', *VARIANTS))}")
    for way in VARIANTS:
        slow = [f"{s} {k}: {v['find'][0]:.0f}, {v[way][0]:.0f}" for (s, k), v in mid.items() if v[way][0] - v["find"][0] > 100]
        print(f"`{way}`, more than 100 ms above `find`: {len(slow)}", *slow, sep="\n  ")
    print("\nthe nine, each pair of `find` and `first` in ms, in the order of the repeats")
    for (s, k), ways in by.items():
        if s == "nine":
            print(f"  {k}: " + "; ".join(f"{a['us'] / 1000:.0f}, {b['us'] / 1000:.0f}" for a, b in zip(ways["find"], ways["first"], strict=True)))
    print(f"\neach request: ms {', '.join(WAYS)}; kilo-heartbeats find, first, after")
    for (s, k), v in mid.items():
        print(f"  {s} {k}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {', '.join(f'{v[w][1]:.0f}' for w in ('find', *VARIANTS))}")


def tables(out: Path) -> None:
    traces(out)
    answers(out)
    swept(out)
    times(out)


def main(args: list[str]) -> None:
    match args:
        case [("trace" | "typed" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"trace": trace, "typed": typed, "sweep": sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
