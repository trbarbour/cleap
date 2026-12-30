#!/usr/bin/env python3
"""Step M182A: `#logic_neg_find` with a second search after a missed division. PROTOCOL.md has the rules.

    python3 scripts/m182a/measure.py asked DIR         # steps M170's and M174's requests, each once; three processes
    python3 scripts/m182a/measure.py sweep DIR         # step M143A's requests before and now, each once; three processes
    python3 scripts/m182a/measure.py misses DIR        # step M182's queries, whose search missed a division, each once; three processes
    python3 scripts/m182a/measure.py ways DIR          # step M186's queries with alternatives, at three limits, each once; three processes
    python3 scripts/m182a/measure.py time DIR REPEAT   # step M179's requests about choices, one process; REPEAT is 0 to 2
    python3 scripts/m182a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m182a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m182a/data

First `lake build` here. The requests are those steps' own, and their records say what the command replied before."""

from __future__ import annotations

import importlib.util
import lzma
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m182a_before", "now": "#logic_neg_find", "before again": "#m182a_before"}
LIMITS = (200_000, 100_000, 50_000)
KINDS = ("asked", "sweep", "misses", "ways")


def load(name: str, path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


def step(name: str) -> Any:
    return load(f"{name}_measure", HERE.parent / name / "measure.py")


M179, M182, M186 = step("m179"), step("m182"), step("m186")
del sys.modules["queries"]  # step M186's; step M143A's program loads another one of this name
M170A, M143, M178A = M179.M170A, M179.M143, M179.M178A
# Those steps' runs, with this step's build and commands.
M170A.HERE = M179.HERE = M182.HERE = HERE
M179.WAYS = WAYS


def records(step: str, name: str) -> list[dict[str, Any]]:
    rs: list[dict[str, Any]] = M143.load(HERE.parent / step / "data" / f"{name}.jsonl")
    return rs


# The runs


def misses(out: Path) -> None:
    keys = sorted({r["key"] for r in records("m182", "command")})
    files = M182.written(keys, out, "c", 'trial KEY TURN alone "now" TERM\n', 8)
    M182.write(out / "misses.jsonl", M182.trials(out, "misses", files))


def ways(out: Path) -> None:
    by_query: dict[str, list[Any]] = defaultdict(list)
    for r in M186.requests():
        by_query[r.q].append(r)
    files = []
    for i, rs in enumerate(by_query.values()):
        asked = "".join(f'trial_under {n} "{r.key}" 0 "now" {M186.asked(r.q, r.need)}\n' for r in rs for n in LIMITS)
        files.append((f"w{i:03}", M186.HEAD + rs[0].declared + asked))
    M182.write(out / "ways.jsonl", M182.trials(out, "ways", files))


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {k: (out / f"{k}.jsonl").read_bytes() for k in KINDS}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The tables


def words(r: dict[str, Any]) -> str:
    return "\n".join(m["text"] for m in r["said"])


def verdict(r: dict[str, Any]) -> str:
    v: str = M182.verdict(r)
    return v


def compared(title: str, before: dict[Any, dict[str, Any]], now: dict[Any, dict[str, Any]]) -> None:
    """Each request before and now. It ends the program at a lost answer or a contradiction."""
    assert before.keys() == now.keys(), title
    pairs = Counter((verdict(before[k]), verdict(now[k])) for k in now)
    same = sum(words(before[k]) == words(now[k]) for k in now)
    print(f"\n## {title}\n\n{len(now)} requests, {same} with the same text; answers before and now: {dict(pairs)}")
    bad = [k for k in now if verdict(before[k]) != "-" and verdict(now[k]) != verdict(before[k])]
    print(f"lost or contradicted: {bad or 'none'}")
    gained = [k for k in now if verdict(before[k]) == "-" != verdict(now[k])]
    print(f"gained ({len(gained)}): " + ", ".join(map(str, gained)))


def plain(r: dict[str, Any]) -> dict[str, Any]:
    """A record of step M170A's form, which has only the text."""
    return {"said": [{"error": r["text"].startswith("#logic_neg_find: "), "text": r["text"]}]}


def tables(out: Path) -> None:
    asked = {r["key"]: plain(r) for r in M143.load(out / "asked.jsonl")}
    compared("Steps M170's and M174's requests", {r["key"]: plain(r) for r in records("m179", "asked")}, asked)
    swept = {(r["key"], r["side"]): r for r in M143.load(out / "sweep.jsonl")}
    keys = [k for k, s in swept if s == "now"]
    compared("Step M143A's requests", {k: swept[k, "before"] for k in keys}, {k: swept[k, "now"] for k in keys})

    old = {(r["key"], r["side"]): r for r in records("m182", "command")}
    now = {r["key"]: r for r in M143.load(out / "misses.jsonl")}
    compared("Step M182's queries", {k: old[k, "now"] for k in now}, now)
    print("another text than step M182's private copy with the second search:", [k for k in now if words(now[k]) != words(old[k, "retry"])] or "none")

    shares = {(r["key"], r["limit"], r["side"]): r for r in records("m186", "shares")}
    after = {(r["key"], r["limit"]): r for r in M143.load(out / "ways.jsonl")}
    for n in LIMITS:
        compared(f"Step M186's queries with alternatives, at {n:,}", {k: shares[k[0], n, "command"] for k in after if k[1] == n}, {k: r for k, r in after.items() if k[1] == n})
    wrong = [k for k, r in after.items() if (t := {q.key: q.right for q in M186.requests()}[k[0]]) != "open" and verdict(r) not in ("-", t[0])]
    print("wrong:", wrong or "none")
    times(out)


def times(out: Path) -> None:
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in [x for p in sorted(out.glob("time-*.jsonl")) for x in M143.load(p)] or M143.load(out / "time.jsonl"):
        by[r["set"], r["request"]][r["way"]].append(r)
    text = {k: {w: rs[0]["text"] for w, rs in ways.items()} for k, ways in by.items()}
    ms = {k: {w: statistics.median(r["us"] for r in rs) / 1000 for w, rs in ways.items()} for k, ways in by.items()}
    beats = {k: {w: statistics.median(r["beats"] for r in rs) for w, rs in ways.items()} for k, ways in by.items()}
    spoken = M178A.spoken
    print(f"\n## Step M179's requests about choices, medians of three\n\n{len(by)} requests, {sum(t['before'] == t['now'] for t in text.values())} with the same text")
    print("s: " + ", ".join(f"{w} {sum(v[w] for v in ms.values()) / 1000:.1f}" for w in WAYS) + "; thousands of heartbeats: " + ", ".join(f"{w} {sum(v[w] for v in beats.values()):.0f}" for w in ("before", "now")))
    for k, t in text.items():
        a, b = spoken(t["before"]), spoken(t["now"])
        if t["before"] != t["now"] or ms[k]["now"] - ms[k]["before"] > 100:
            print(f"  {k[0]} {k[1]}: {a} -> {b}; {ms[k]['before']:.0f} -> {ms[k]['now']:.0f} ms, before again {ms[k]['before again']:.0f}; {beats[k]['before']:.0f} -> {beats[k]['now']:.0f}")
        assert a in ("open", b), f"LOST: {k}: {a} -> {b}"


def main(args: list[str]) -> None:
    match args:
        case [("asked" | "sweep" | "misses" | "ways" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": M170A.asked, "sweep": M170A.sweep, "misses": misses, "ways": ways, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            M179.timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
