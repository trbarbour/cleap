#!/usr/bin/env python3
"""Step M146: packs a run without loss, and prints its tables.

    summary.py pack DIR           # writes DIR/runs.jsonl, then prints the tables
    summary.py read [DIR]         # prints the tables from runs.jsonl, here or in DIR

A text is packed as its verdict and the hash of its bytes. Lean's message about a limit keeps the place that it names."""
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Iterator
from pathlib import Path
from statistics import median
from typing import Literal, NamedTuple, TypedDict

HERE = Path(__file__).resolve().parent
STARTS = {"has a result": "yes", "certified": "no", "excluded": "no", "unanswered": "open", "unattainable": "open"}
ORDERS = ("now", "record", "settle")
PARTS = ("ask", "settle", "record", "names", "render")


class Cost(TypedDict):
    micros: int
    beats: int


class Trace(TypedDict):
    kind: Literal["trace"]
    key: str
    ask: Cost
    settle: Cost
    settled: bool
    record: Cost
    stopped: bool
    names: Cost
    count: int
    render: Cost
    length: int


class Said(TypedDict):
    kind: Literal["time", "edge"]
    key: str
    order: str
    limit: int
    us: int
    """0 at an edge."""
    least: int
    """The order's least limit, at an edge."""
    beats: int
    verdict: str
    text: str


class Runs(NamedTuple):
    traces: list[Trace]
    times: list[Said]
    edges: list[Said]


def verdict(text: str, error: bool) -> str:
    if error:
        if m := re.search(r"timeout at `([^`]*)`", text):
            return f"limit at {m[1]}"
        if "maximum recursion depth" in text:
            return "depth"
        if "(kernel) deterministic timeout" in text:
            return "limit in the kernel"
        return "limit" if "maximum number of heartbeats" in text else "error"
    return next(v for start, v in STARTS.items() if text.startswith(start))


def unpack(line: str) -> Iterator[dict[str, object]]:
    match line.split("\t"):
        case ["TRACE", key, text]:
            yield {"kind": "trace", "key": key, **json.loads(text)}
        case ["TIME" | "EDGE" as kind, key, order, limit, text]:
            r = json.loads(text)
            texts = "\n".join(m["text"] for m in r["said"])
            [first] = {verdict(m["text"], m["error"]) for m in r["said"][-1:]}
            yield {"kind": kind.lower(), "key": key, "order": order, "limit": int(limit), "us": r.get("us", 0), "least": r.get("least") or 0, "beats": r["beats"], "verdict": first,
                   "text": hashlib.sha256(texts.encode()).hexdigest()[:12]}


def load(path: Path) -> Runs:
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    return Runs(*([r for r in rows if r["kind"] == kind] for kind in ("trace", "time", "edge")))


def spread(xs: list[float]) -> str:
    ys = sorted(xs)
    return f"median {median(ys):.1f}, 95% {ys[int(0.95 * (len(ys) - 1))]:.1f}, most {ys[-1]:.1f}"


def group(key: str) -> str:
    return key.split("|")[0]


def traces(runs: Runs) -> None:
    print("== the parts in today's order")
    for g in dict.fromkeys(group(t["key"]) for t in runs.traces):
        some = [t for t in runs.traces if group(t["key"]) == g]
        print(f"  {g}, {len(some)} requests, {sum(t['settled'] for t in some)} settled, {sum(t['stopped'] for t in some)} stopped in the record, up to {max(t['count'] for t in some)} names")
        for p in PARTS:
            costs: list[Cost] = [t[p] for t in some]  # type: ignore[literal-required]
            print(f"    {p:7} ms: {spread([c['micros'] / 1000 for c in costs])}; thousands of heartbeats: {spread([c['beats'] for c in costs])}")


def times(runs: Runs) -> None:
    by: dict[str, dict[str, list[Said]]] = defaultdict(lambda: defaultdict(list))
    for r in runs.times:
        by[r["key"]][r["order"]].append(r)
    print("\n== the commands at Lean's usual limit")
    for g in dict.fromkeys(map(group, by)):
        some = {k: x for k, x in by.items() if group(k) == g}
        for o in ORDERS:
            print(f"  {g:9} {o:7} {len(some):3}: {dict(Counter(x[o][0]['verdict'] for x in some.values()).most_common())}; ms: {spread([median(r['us'] for r in x[o]) / 1000 for x in some.values()])}")
    replies = differ = slower = faster = 0
    most = 0.0
    for k, x in by.items():
        for o in ORDERS:
            if len({r["text"] for r in x[o]}) > 1:
                print(f"  the repeats differ: {k}, {o}: {[r['verdict'] for r in x[o]]}")
        now = x["now"][0]
        replied = now["verdict"] in STARTS.values()
        replies += replied
        for o in ORDERS[1:]:
            other = x[o][0]
            if other["text"] != now["text"]:
                differ += replied
                print(f"  {'DIFFERENT' if replied else 'changed'}: {k}: now {now['verdict']} ({now['beats']}), {o} {other['verdict']} ({other['beats']})")
            d = (median(r["us"] for r in x[o]) - median(r["us"] for r in x["now"])) / 1000
            work = median(r["beats"] for r in x[o]) - median(r["beats"] for r in x["now"])
            most = max(most, abs(work))
            faster += d < -100
            slower += d > 100
            if d > 100:
                print(f"  slower: {k}, {o}: {d:.0f} ms more than {median(r['us'] for r in x['now']) / 1000:.0f}, {work:+.0f} thousand heartbeats of {now['beats']}")
    print(f"  {replies} requests have a reply today, and in the other orders {differ} of {2 * replies} texts differ from it")
    print(f"  {slower} medians are more than 100 ms higher than today's and {faster} more than 100 ms lower; the medians of the heartbeats differ by at most {most:.0f} thousand")


def edges(runs: Runs) -> None:
    print("\n== at the edge: the least limits, and what each order says there")
    by: dict[str, dict[int, dict[str, Said]]] = defaultdict(lambda: defaultdict(dict))
    for r in runs.edges:
        by[r["key"]][r["limit"]][r["order"]] = r
    for k, limits in by.items():
        least = {o: r["least"] for o, r in next(iter(limits.values())).items()}
        print(f"  {k}: " + ", ".join(f"{o} {n}" for o, n in least.items()))
        for limit, x in sorted(limits.items()):
            print(f"    {limit:7}: " + "; ".join(f"{o} {x[o]['verdict']} ({x[o]['beats']})" for o in ORDERS))


def main() -> None:
    match sys.argv[1:]:
        case ["pack", d]:
            path = Path(d) / "runs.jsonl"
            lines = [line for f in sorted(Path(d).glob("*/*.out")) for line in f.read_text().splitlines()]
            path.write_text("".join(json.dumps(x, ensure_ascii=False, separators=(",", ":")) + "\n" for line in lines for x in unpack(line)))
        case ["read", *some]:
            path = (Path(some[0]) if some else HERE) / "runs.jsonl"
        case _:
            sys.exit(__doc__)
    runs = load(path)
    traces(runs)
    times(runs)
    edges(runs)


if __name__ == "__main__":
    main()
