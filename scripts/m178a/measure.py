#!/usr/bin/env python3
"""Step M178A: `#logic_neg_find` for queries with choices. PROTOCOL.md has the rules.

    python3 scripts/m178a/measure.py asked DIR         # steps M170's and M174's requests, each once; three processes
    python3 scripts/m178a/measure.py sweep DIR         # step M143A's requests before and now, each once; three processes
    python3 scripts/m178a/measure.py time DIR REPEAT   # the queries with choices, one process; REPEAT is 0 to 2
    python3 scripts/m178a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m178a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m178a/data

First `lake build` here. Step M170A's program asks the first two kinds of requests, and step M178's reads the replies about its queries."""

from __future__ import annotations

import importlib.util
import lzma
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m178a_before", "now": "#logic_neg_find", "before again": "#m178a_before"}


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M170A = load("m170a_measure", HERE.parent / "m170a" / "measure.py")
M178 = load("m178_measure", HERE.parent / "m178" / "measure.py")
M170A.HERE = HERE  # its runs then use this directory's build
M174, M143 = M170A.M174, M170A.M143
RUN = "(⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {0}.ctx {0}.L)"
FIXTURES = {"stops": (4, 6), "halts": (5, 6)}
"""Queries of `Cleap/Tests/M178Tests.lean` with alternatives whose search stops."""


def requests() -> list[Any]:
    """The queries with choices: step M178's, two of its tests, and those that `#logic_neg_find` left to the table because of the query's form in step M174's record."""

    def request(group: str, key: str, q: str, inputs: tuple[int, ...], scope: str, module: str) -> Any:
        return M174.M163.M154.Request(group, key, f"{q}.replyAny (Request.any ({q}.input {' '.join(map(str, inputs))})) {RUN.format(q)}", (scope,), module, q, inputs)

    held = [request("m178", k, name, i, "open M178.Held Cleap.Bridge.NegTable", "Held") for k, (name, i) in M178.REQUESTS.items()]
    tests = [request("tests", f"{q}({i})", q, (i,), "open Cleap.Tests.M178Tests Cleap.Bridge.NegTable", "Cleap.Tests.M178Tests") for q, inputs in FIXTURES.items() for i in inputs]
    return [*held, *tests, *(r for r in M174.everything() if r.group in {"other", "existing"})]


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    rs, ways = requests(), list(WAYS)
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


# The tables


def by_search(text: str) -> bool:
    return not text.startswith(("asked the query's table", "undecided"))


def spoken(text: str) -> str:
    """The answer in one word. An open alternative's lines come before the table's reply."""
    at = text.find("asked the query's table")
    return str(M174.spoken(text[at:] if at > 0 else text))


def same_requests(out: Path) -> None:
    old = {r["key"]: r["text"] for r in M143.load(HERE.parent / "m170a" / "data" / "asked.jsonl")}
    rs = M143.load(out / "asked.jsonl")
    assert old.keys() == {r["key"] for r in rs}
    changed = [r for r in rs if r["text"] != old[r["key"]]]
    print(f"## Steps M170's and M174's {len(rs)} requests\n\nthe same text as step M170A recorded: {len(rs) - len(changed)}")
    for r in changed:
        was, now = spoken(old[r["key"]]), spoken(r["text"])
        assert was in ("open", now), f"lost: {r['key']}"
        print(f"  {r['key']}: {was}, now {now} ({'search' if by_search(r['text']) else 'table'})")


def swept(out: Path) -> None:
    by: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for r in M143.load(out / "sweep.jsonl"):
        by[r["key"]][r["side"]] = r
    pairs = [(k, M174.said(v["before"]), M174.said(v["now"])) for k, v in by.items()]
    changed = [(k, a, b) for k, a, b in pairs if a != b]
    lost = [k for k, a, b in changed if spoken(a) != "open" and spoken(b) != spoken(a)]
    beats = [sum(v[w]["beats"] for v in by.values()) for w in ("before", "now")]
    print(f"\n## Step M143A's {len(by)} recorded requests\n\nthe same reply {len(pairs) - len(changed)}; lost or turned round {len(lost)} {lost}; heartbeats {100 * (beats[1] / beats[0] - 1):+.1f}%")
    kinds = Counter((spoken(a), "search" if by_search(a) else "table", spoken(b), "search" if by_search(b) else "table") for _, a, b in changed)
    for (a, x, b, y), n in kinds.items():
        print(f"  {a} ({x}) to {b} ({y}): {n}")
    for key, was, now in changed:
        print(f"  {key}\n    {M174.short(was)}\n    {M174.short(now)}")


def times(out: Path) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    for k, ways in by.items():
        assert all(len({x["text"] for x in xs}) == 1 for xs in ways.values()), f"two texts: {k}"
    text = {k: {w: xs[0]["text"] for w, xs in ways.items()} for k, ways in by.items()}
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    m163, right = M178.step_m163(), 0
    for (group, key), t in text.items():
        was, now = spoken(t["before"]), spoken(t["now"])
        assert was in ("open", now), f"lost: {key}"
        if group == "m178":
            name, i = M178.REQUESTS[key]
            truth = M178.QUERIES[name].asked[i]
            assert now in ("open", "yes" if truth else "no"), f"wrong: {key}"
            if t["now"].startswith(("has a result", "no result", "undecided")):
                fast = t["now"].split("asked the query's table")[0].strip()
                assert M178.right(m163, name, i, fast), f"a wrong text: {key}\n{fast}"
                right += 1
    print(f"\n## Queries with choices, medians of {len({r['repeat'] for r in runs})}\n\n{right} replies about step M178's queries read from their text alone, and right")
    print(f"\nset | requests | answered: before | now | s: {' | '.join(WAYS)} | kilo-heartbeats: before | now")
    for name in [*dict.fromkeys(g for g, _ in by), "all"]:
        keys = [k for k in by if name in (k[0], "all")]
        answered = [sum(spoken(text[k][w]) != "open" for k in keys) for w in ("before", "now")]
        print(f"{name} | {len(keys)} | {answered[0]} | {answered[1]} | {' | '.join(f'{sum(mid[k][w][0] for k in keys) / 1000:.1f}' for w in WAYS)} | {' | '.join(f'{sum(mid[k][w][1] for k in keys):.0f}' for w in ('before', 'now'))}")
    slower = sorted(((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by), reverse=True)
    print("more than 100 ms slower: " + ("; ".join(f"{s} {k} {d:.0f} ms" for d, (s, k) in slower if d > 100) or "none"))
    print("the largest losses, ms: " + "; ".join(f"{s} {k}: {mid[s, k]['before'][0]:.0f}, {mid[s, k]['now'][0]:.0f}" for _, (s, k) in slower[:8]))
    print("\neach request: before, now; ms before, now, before again; kilo-heartbeats before, now")
    for (s, key), v in mid.items():
        t = text[s, key]
        print(f"  {s} {key}: {spoken(t['before'])}, {spoken(t['now'])}; {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}")


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("asked", "sweep")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    same_requests(out)
    swept(out)
    times(out)


def main(args: list[str]) -> None:
    match args:
        case [("asked" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": M170A.asked, "sweep": M170A.sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
