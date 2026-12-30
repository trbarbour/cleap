#!/usr/bin/env python3
"""Step M186A: `#logic_neg_find` before and after an alternative may use what the others left. PROTOCOL.md has the rules.

    python3 scripts/m186a/measure.py ways DIR          # step M186's queries at five limits, before and now; three processes
    python3 scripts/m186a/measure.py time DIR REPEAT   # step M179's requests about choices, one process; REPEAT is 0 to 2
    python3 scripts/m186a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m186a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m186a/data

First `lake build` here and in scripts/m186. The requests are those steps' own."""

from __future__ import annotations

import importlib.util
import lzma
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m186a_before", "now": "#logic_neg_find", "before again": "#m186a_before"}
LIMITS = (200_000, 100_000, 50_000, 20_000, 10_000)
Record = dict[str, Any]


def step(name: str) -> Any:
    path = HERE.parent / name / "measure.py"
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(f"{name}_measure", path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


M179, M186 = step("m179"), step("m186")
# Step M186's private copy with equal parts, and the command.
M186.SIDES, M186.LIMITS = ("equal", "command"), LIMITS
# Step M179's runs, with this step's build and commands.
M179.HERE = M179.M170A.HERE = HERE
M179.WAYS = WAYS


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {"ways": (out / "shares.jsonl").read_bytes(), "time": b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))}
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    right = {q.key: q.right for q in M186.requests()}
    at: dict[tuple[str, int, str], Record] = {(r["key"], r["limit"], r["side"]): r for r in M179.M143.load(out / "ways.jsonl")}
    assert len(at) == len(right) * len(LIMITS) * 2
    print("## Step M186's queries\n")
    lost, wrong = [], []
    for n in LIMITS:
        was, now = ({k: at[k, n, side] for k in right} for side in M186.SIDES)
        a, b = ({k: M186.verdict(r) for k, r in rs.items()} for rs in (was, now))
        lost += [(k, n) for k in right if a[k] not in ("open", b[k])]
        wrong += [(k, n) for k in right if b[k] != "open" != right[k] != b[k]]
        gained = [k for k in right if a[k] == "open" != b[k]]
        same = sum(M186.text(was[k]) == M186.text(now[k]) for k in right)
        beats = [sum(r["beats"] for r in rs.values()) / 10**6 for rs in (was, now)]
        print(f"{n}: answered {sum(v != 'open' for v in a.values())} -> {sum(v != 'open' for v in b.values())} of {len(right)}, {same} with the same text; {beats[0]:,.0f} -> {beats[1]:,.0f} million heartbeats; gained: {', '.join(gained) or 'none'}")
    print(f"lost: {lost or 'none'}; wrong: {wrong or 'none'}")
    times(out)
    if lost or wrong:
        sys.exit("STOP: a reply is lost or wrong")


def times(out: Path) -> None:
    by: dict[tuple[str, str], dict[str, list[Record]]] = defaultdict(lambda: defaultdict(list))
    for r in M179.M143.load(out / "time.jsonl"):
        if not r["request"].startswith("plain("):  # one alternative; the private copy doesn't read it, and the command searches it without a share
            by[r["set"], r["request"]][r["way"]].append(r)
    ms = {k: {w: statistics.median(r["us"] for r in rs) / 1000 for w, rs in ways.items()} for k, ways in by.items()}
    beats = {k: {w: statistics.median(r["beats"] for r in rs) for w, rs in ways.items()} for k, ways in by.items()}
    other = [k for k, ways in by.items() if len({r["text"] for rs in ways.values() for r in rs}) > 1]
    print(f"\n## Step M179's requests about choices, medians of three\n\n{len(by)} requests; another text: {other or 'none'}")
    print("s: " + ", ".join(f"{w} {sum(v[w] for v in ms.values()) / 1000:.1f}" for w in WAYS) + "; thousands of heartbeats: " + ", ".join(f"{w} {sum(v[w] for v in beats.values()):.0f}" for w in ("before", "now")))
    more = Counter({k: v["now"] - v["before"] for k, v in ms.items()})
    print("most slower, ms: " + ", ".join(f"{k[0]} {k[1]} {d:.0f}" for k, d in more.most_common(3)))
    print("more than 100 ms slower: " + (", ".join(f"{k[0]} {k[1]} {d:.0f}" for k, d in more.items() if d > 100) or "none"))


def main(args: list[str]) -> None:
    match args:
        case [("ways" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"ways": M186.shares, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, ("0" | "1" | "2") as repeat]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            M179.timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
