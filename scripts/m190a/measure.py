#!/usr/bin/env python3
"""Step M190A: `#logic_neg_find` for a query with choices where an alternative isn't read. PROTOCOL.md has the rules.

    python3 scripts/m190a/measure.py make              # writes HeldUnread.lean, the queries of step M190; then `lake build` here
    python3 scripts/m190a/measure.py time DIR REPEAT   # every third of step M190's requests, in one process; REPEAT is 0 to 2
    python3 scripts/m190a/measure.py hard DIR REPEAT   # added after the run: the six requests with a search that stops at its limits
    python3 scripts/m190a/measure.py replies DIR       # all 267 of step M190's requests, both ways, each once; three processes
    python3 scripts/m190a/measure.py asked DIR         # steps M170's and M174's 877 requests, both ways, each once; three processes
    python3 scripts/m190a/measure.py sweep DIR         # step M143A's 941 requests, both ways, each once; three processes
    python3 scripts/m190a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m190a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m190a/data

The requests, the runs and the program that reads a reply back are step M190's."""

from __future__ import annotations

import importlib.util
import lzma
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m190a_before", "now": "#logic_neg_find", "before again": "#m190a_before"}
SLOWER = 100
"""Milliseconds. A median loss above this is named."""


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M190 = load("m190_measure", HERE.parent / "m190" / "measure.py")
M179, M170A, M143 = M190.M179, M190.M170A, M190.M143
# Step M190's runs, with this step's build, commands and place for the records.
M170A.HERE = M179.HERE = M190.HERE = HERE
M179.WAYS = M190.WAYS = WAYS
RECORDS = HERE.parent / "m190" / "data"
QUERIES = [*M190.QUERIES, *M190.LATE]
Key = tuple[str, str]


def make() -> None:
    M190.make()
    path = HERE / "HeldUnread.lean"
    path.write_text(path.read_text().replace("import Cleap.Bridge.M190Find\n", "import Cleap.Bridge.NegFind\n"))


def timed(out: Path, repeat: int, requests: list[Any]) -> None:
    out.mkdir(parents=True, exist_ok=True)
    M179.everything = lambda: [M190.Everything(r) for r in requests]
    M179.timed(out, repeat)


def hard() -> list[Any]:
    """No other request that stays open has a search that stops at its limits, and every third request leaves them all out."""
    return [r for r in M190.held(QUERIES) if r.group == "knapsack" and r.key.endswith("(4)")]


def replies(out: Path) -> None:
    everything = {f"{r.group}|{r.key}": r for r in M190.held(QUERIES)}
    M170A.requests = lambda: everything
    place = out / "replies"
    place.mkdir(exist_ok=True)
    M190.asked(place)
    (place / "asked.jsonl").rename(out / "replies.jsonl")


def end(text: str) -> str:
    said = M190.spoken(text)
    return "open" if said == "open" else f"{said}, {'search' if M190.by_search(text) else 'table'}"


def replied(out: Path) -> None:
    asked = M190.asked_of(QUERIES)
    old = {(r["set"], r["request"]): r["text"] for name in ("time", "late") for r in M143.load(RECORDS / f"{name}.jsonl") if r["way"] == "now"}
    now: dict[str, dict[Key, str]] = defaultdict(dict)
    for r in M143.load(out / "replies.jsonl"):
        group, key = r["key"].split("|")
        now[r["side"]][group, key] = r["text"]
    assert now["now"].keys() == now["before"].keys() == old.keys() == asked.keys()
    faults: list[tuple[Any, ...]] = []
    read = 0
    for k, (q, need, value) in asked.items():
        truth = "yes" if q.truth(need, value) else "no"
        was, is_ = (M190.spoken(now[w][k]) for w in ("before", "now"))
        if was not in ("open", truth) or is_ not in ("open", truth) or (was != "open" and is_ == "open") or end(now["now"][k]) != end(old[k]):
            faults.append((k, truth, was, is_, end(old[k])))
        if said := now["now"][k].split("asked the query's table")[0].strip():
            read += 1
            if not M190.right(q, need, value, said):
                faults.append((k, said))
    other = [k for k in asked if now["now"][k] != old[k]]
    print(f"## Step M190's {len(asked)} requests\n\nwrong, lost, or with another end than step M190's record: {len(faults)} {faults or ''}\ntexts of the search read back: {read}")
    print(f"another text than step M190's record: {len(other)}; not about a stopped search: {[k for k in other if 'the fast search reached' not in old[k]] or 'none'}")
    print("before to now: " + "; ".join(f"{a} to {b}: {n}" for (a, b), n in sorted(Counter((end(now["before"][k]), end(now["now"][k])) for k in asked).items())))


def times(out: Path, name: str, title: str) -> None:
    by: dict[Key, dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    place = out / "hard" if name == "hard" else out
    runs = [r for p in sorted(place.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / f"{name}.jsonl")
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ws.items()} for k, ws in by.items()}
    ends = {k: end(ws["now"][0]["text"]) for k, ws in by.items()}
    print(f"\n## Times, {title}: {len(by)}, medians of {len({r['repeat'] for r in runs})}\n\nend now | requests | median ms: {' | '.join(WAYS)} | sum of kilo-heartbeats: before | now")
    for e in sorted(set(ends.values())):
        for late in (False, True):
            keys = [k for k in by if ends[k] == e and k[0] not in ("none", "nine") and (k[0] in ("knapsack", "shared")) == late]
            if keys:
                ms = " | ".join(f"{statistics.median(mid[k][w][0] for k in keys):.0f}" for w in WAYS)
                print(f"{e}{', added after the freeze' if late else ''} | {len(keys)} | {ms} | {' | '.join(f'{sum(mid[k][w][1] for k in keys):.0f}' for w in ('before', 'now'))}")
    print("all, s: " + ", ".join(f"{w} {sum(v[w][0] for v in mid.values()) / 1000:.1f}" for w in WAYS))
    slower = sorted(((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by), reverse=True)
    print(f"more than {SLOWER} ms slower: " + ("; ".join(f"{s} {k} {d:.0f} ms" for d, (s, k) in slower if d > SLOWER) or "none"))
    print("each request: end now; ms before, now, before again; kilo-heartbeats before, now")
    for k, v in mid.items():
        print(f"  {k[0]} {k[1]}: {ends[k]}; {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}")


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("replies", "asked", "sweep")}
    for name, place in (("time", out), ("hard", out / "hard")):
        texts[name] = b"".join(p.read_bytes() for p in sorted(place.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    replied(out)
    times(out, "time", "every third request")
    times(out, "hard", "a search that stops at its limits")
    M190.recorded(out)


def main(args: list[str]) -> None:
    match args:
        case ["make"]:
            make()
        case [("replies" | "asked" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"replies": replies, "asked": M190.asked, "sweep": M170A.sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat), M190.held(QUERIES)[::3])
        case ["hard", directory, repeat]:
            timed(Path(directory).resolve() / "hard", int(repeat), hard())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
