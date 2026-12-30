#!/usr/bin/env python3
"""Step M179A: `#logic_neg_find` for one value of a query with choices. PROTOCOL.md has the rules.

    python3 scripts/m179a/measure.py asked DIR         # steps M170's and M174's requests, each once; three processes
    python3 scripts/m179a/measure.py sweep DIR         # step M143A's requests before and now, each once; three processes
    python3 scripts/m179a/measure.py time DIR REPEAT   # step M179's requests, one process; REPEAT is 0 to 2
    python3 scripts/m179a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m179a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m179a/data

First `lake build` here. The requests, the runs and the records that the replies are compared with are step M179's."""

from __future__ import annotations

import importlib.util
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m179a_before", "now": "#logic_neg_find", "before again": "#m179a_before"}


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M179 = load("m179_measure", HERE.parent / "m179" / "measure.py")
M170A, M143, M178A = M179.M170A, M179.M143, M179.M178A
RECORDS = HERE.parent / "m179" / "data"
# Step M179's runs, with this step's build, commands and place for the records.
M170A.HERE = M179.HERE = HERE
M179.WAYS = WAYS


def same_requests(out: Path) -> None:
    old = {r["key"]: r["text"] for r in M143.load(RECORDS / "asked.jsonl")}
    rs = {r["key"]: r["text"] for r in M143.load(out / "asked.jsonl")}
    assert old == rs, [k for k in old if old[k] != rs.get(k)]
    print(f"## Steps M170's and M174's requests\n\n{len(rs)} requests, all with the text of step M179's record")


def swept(out: Path) -> None:
    def sides(path: Path) -> dict[tuple[str, str], dict[str, Any]]:
        return {(r["key"], r["side"]): r for r in M143.load(path)}

    def words(r: dict[str, Any]) -> Any:
        """An error begins with the command's name, and step M179's had another."""
        return [(m["error"], m["text"].replace("#m179_find", "#logic_neg_find")) for m in r["said"]]

    old, new = sides(RECORDS / "sweep.jsonl"), sides(out / "sweep.jsonl")
    assert old.keys() == new.keys()
    other = [k for k in old if words(old[k]) != words(new[k])]
    assert not other, other
    keys = {k for k, _ in new}
    changed = sum(words(new[k, "before"]) != words(new[k, "now"]) for k in keys)
    beats = [sum(new[k, w]["beats"] for k in keys) for w in ("before", "now")]
    print(f"\n## Step M143A's requests\n\n{len(keys)} requests, all with the texts of step M179's record; {changed} changed; heartbeats {100 * (beats[1] / beats[0] - 1):+.1f}%")


def times(out: Path) -> None:
    def runs(place: Path) -> Any:
        return [r for p in sorted(place.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(place / "time.jsonl")

    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs(out):
        by[r["set"], r["request"]][r["way"]].append(r)
    old = {(r["set"], r["request"], r["way"]): r["text"] for r in runs(RECORDS)}
    for (s, k), ways in by.items():
        for w, xs in ways.items():
            assert {x["text"] for x in xs} == {old[s, k, w]}, f"another text than step M179's: {s} {k} {w}"
    assert len(old) == 3 * len(by)
    text = {k: {w: xs[0]["text"] for w, xs in ways.items()} for k, ways in by.items()}
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    print(f"\n## Step M179's requests, medians of {len({r['repeat'] for r in runs(out)})}\n\n{len(by)} requests, all with the texts of step M179's record")
    print(f"\nset | requests | answered: before | now | s: {' | '.join(WAYS)} | kilo-heartbeats: before | now")
    for name in [*dict.fromkeys(g for g, _ in by), "all"]:
        keys = [k for k in by if name in (k[0], "all")]
        answered = [sum(M178A.spoken(text[k][w]) != "open" for k in keys) for w in ("before", "now")]
        print(
            f"{name} | {len(keys)} | {answered[0]} | {answered[1]} | {' | '.join(f'{sum(mid[k][w][0] for k in keys) / 1000:.1f}' for w in WAYS)} | {' | '.join(f'{sum(mid[k][w][1] for k in keys):.0f}' for w in ('before', 'now'))}"
        )
    slower = sorted(((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by), reverse=True)
    print("more than 100 ms slower: " + ("; ".join(f"{s} {k} {d:.0f} ms" for d, (s, k) in slower if d > 100) or "none"))
    print("\neach request: before, now; ms before, now, before again; kilo-heartbeats before, now")
    for (s, key), v in mid.items():
        t = text[s, key]
        print(f"  {s} {key}: {M178A.spoken(t['before'])}, {M178A.spoken(t['now'])}; {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}")


def tables(out: Path) -> None:
    same_requests(out)
    swept(out)
    times(out)


def main(args: list[str]) -> None:
    match args:
        case [("asked" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": M170A.asked, "sweep": M170A.sweep, "pack": M179.pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            M179.timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
