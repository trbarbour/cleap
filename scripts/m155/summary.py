#!/usr/bin/env python3
"""Step M155: packs a run without loss, and prints its tables.

    summary.py outside DIR     # the lines of DIR/old.in that step M145's theorem doesn't keep
    summary.py pack DIR        # writes DIR/runs.jsonl and DIR/finder.tsv, then prints the tables
    summary.py read [DIR]      # prints the tables from the two files, here or in DIR

A text is packed as its verdict, whether the search answered, and the hash of its bytes."""
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
from typing import Literal, NamedTuple, TypedDict

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ask  # noqa: E402

STARTS = {"has a result": "yes", "certified": "no", "excluded": "no", "no result": "no", "this value is excluded": "no", "unanswered": "open", "unattainable": "open"}
ASKED = "asked the query's table, as `#logic_neg_show` does, since "
QUARTER = 50_000
WAYS = ask.WAYS


class Run(TypedDict):
    kind: Literal["time", "fast"]
    key: str
    way: str
    us: list[int]
    beats: list[int]
    verdict: str
    """Empty for the fast way alone."""
    direct: bool
    text: str


class Data(NamedTuple):
    finder: dict[str, dict[str, ask.Told]]
    whole: dict[str, dict[str, Run]]
    fast: dict[str, dict[str, Run]]


def verdict(text: str, error: bool) -> tuple[str, bool]:
    if error:
        return next((v for part, v in (("maximum recursion depth", "depth"), ("heartbeats", "limit"), ("timeout", "limit")) if part in text), "error"), False
    direct = not text.startswith(ASKED)
    reply = text if direct else text.split("\n", 1)[1]
    return next(v for start, v in STARTS.items() if reply.startswith(start)), direct


def pack(out: Path) -> None:
    runs: dict[tuple[str, str, str], Run] = {}
    for f in sorted(f for d in ("commands", "rest") for f in (out / d).glob("*.out")):
        for line in f.read_text().splitlines():
            match line.split("\t"):
                case ["TIME", key, way, text]:
                    r = json.loads(text)
                    said = "\n".join(m["text"] for m in r["said"])
                    v, direct = verdict(r["said"][-1]["text"], r["said"][-1]["error"])
                    runs["time", key, way] = Run(kind="time", key=key, way=way, us=[r["us"]], beats=[r["beats"]], verdict=v, direct=direct, text=hashlib.sha256(said.encode()).hexdigest()[:12])
                case ["FAST", key, way, text]:
                    r = json.loads(text)
                    x = runs.setdefault(("fast", key, way), Run(kind="fast", key=key, way=way, us=[], beats=[], verdict="", direct=False, text=""))
                    x["us"].append(r["micros"])
                    x["beats"].append(r["beats"])
    (out / "runs.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in runs.values()))
    (out / "finder.tsv").write_text("".join(f"{s}\t{line}\n" for s in ("fresh", "old") for line in (out / f"{s}.finder").read_text().splitlines()))


def load(out: Path) -> Data:
    finder: dict[str, dict[str, ask.Told]] = {}
    lines = (out / "finder.tsv").read_text().splitlines()
    for s in ("fresh", "old"):
        finder[s] = ask.finder([line.split("\t", 1)[1] for line in lines if line.startswith(s + "\t")])
    whole: dict[str, dict[str, Run]] = defaultdict(dict)
    fast: dict[str, dict[str, Run]] = defaultdict(dict)
    for line in (out / "runs.jsonl").read_text().splitlines():
        r: Run = json.loads(line)
        (whole if r["kind"] == "time" else fast)[r["key"]][r["way"]] = r
    return Data(finder, whole, fast)


def finder(told: dict[str, dict[str, ask.Told]]) -> None:
    for s, some in told.items():
        print(f"== the finder alone, {s}: {len(some)} requests")
        for kind in dict.fromkeys(k.split(":")[0] for k in some):
            x = {k: t for k, t in some.items() if k.split(":")[0] == kind}
            yes = {w: {k for k, t in x.items() if t.ways[w][0] != "-"} for w in WAYS}
            out = [k for k in yes["now"] if not x[k].clear]
            twice = [k for k, t in x.items() if not t.clear and t.ways["last"][0] == "-"]
            print(f"  {kind:7} {len(x):4}: answers " + ", ".join(f"{w} {len(yes[w])} (+{len(yes[w] - yes['now'])} -{len(yes['now'] - yes[w])})" for w in WAYS)
                  + f"; today's that the theorem of step M145 doesn't keep {len(out)}; at most {len(twice)} search twice")
        for k, t in some.items():
            if t.ways["now"][0] != "-" and t.ways["all"][0] == "-":
                print(f"    lost with all: {k}")
        for w in WAYS:
            ms = sorted(t.ways[w][2] / 1000 for t in some.values())
            print(f"    {w:6} compiled, ms: median {median(ms):.1f}, 95% {ms[int(0.95 * (len(ms) - 1))]:.1f}, most {ms[-1]:.1f}, sum {sum(ms) / 1000:.1f} s")


def commands(whole: dict[str, dict[str, Run]], fast: dict[str, dict[str, Run]]) -> None:
    print("\n== the whole commands at Lean's usual limit")
    for g in dict.fromkeys(k.split("|")[0] for k in whole):
        some = {k: x for k, x in whole.items() if k.split("|")[0] == g}
        for w in WAYS:
            print(f"  {g:8} {w:6} {len(some):3}: directly {sum(x[w]['direct'] and x[w]['verdict'] != 'error' for x in some.values())}; "
                  f"{dict(Counter(x[w]['verdict'] for x in some.values()).most_common())}; all together {sum(x[w]['us'][0] for x in some.values()) / 1e6:.0f} s")
    for k, x in whole.items():
        if len({x[w]["verdict"] for w in WAYS} & {"yes", "no"}) == 2:
            print(f"  CONTRADICTION: {k}")
        now = x["now"]
        for w in WAYS[1:]:
            a, b = ((r["verdict"], "directly" if r["direct"] else "by the table") for r in (now, x[w]))
            settled = [r[0] in ("yes", "no") for r in (a, b)]
            if a != b:
                print(f"  {'LOST' if settled == [True, False] else 'gained' if settled == [False, True] else 'changed'}: {k}, {w}: {' '.join(a)} -> {' '.join(b)}")
    print("\n== the fast way alone, three times: ms, and thousands of heartbeats")
    for g in dict.fromkeys(k.split("|")[0] for k in fast):
        some = {k: x for k, x in fast.items() if k.split("|")[0] == g}
        for w in WAYS:
            times = sorted(median(x[w]["us"]) / 1000 for x in some.values())
            print(f"  {g:8} {w:6} {len(some):3}: median {median(times):.0f}, 95% {times[int(0.95 * (len(times) - 1))]:.0f}, most {times[-1]:.0f}, sum {sum(times) / 1000:.1f} s; most heartbeats {max(median(x[w]['beats']) for x in some.values()):.0f}")
    for k, x in fast.items():
        ms = {w: median(x[w]["us"]) / 1000 for w in WAYS}
        beats = {w: median(x[w]["beats"]) for w in WAYS}
        for than in ("now", "all"):
            if ms["again"] - ms[than] > 100:
                print(f"  slower than {than}: {k}: {ms[than]:.0f} -> {ms['again']:.0f} ms, heartbeats {beats[than]:.0f} -> {beats['again']:.0f}")
        if ms["all"] - ms["now"] > 100:
            print(f"  all slower than now: {k}: {ms['now']:.0f} -> {ms['all']:.0f} ms, heartbeats {beats['now']:.0f} -> {beats['all']:.0f}")
        if beats["again"] > QUARTER >= beats["now"]:
            print(f"  beyond its quarter: {k}: {beats['again']:.0f}")


def main() -> None:
    match sys.argv[1:]:
        case ["outside", d]:
            told = ask.finder(Path(d, "old.finder").read_text().splitlines())
            names = {k for k, t in told.items() if t.ways["now"][0] != "-" and not t.clear}
            print("\n".join(line for line in Path(d, "old.in").read_text().splitlines() if re.split("\t", line)[0] in names))
            return
        case ["pack", d]:
            out = Path(d)
            pack(out)
        case ["read", *some]:
            out = Path(some[0]) if some else HERE
        case _:
            sys.exit(__doc__)
    data = load(out)
    finder(data.finder)
    commands(data.whole, data.fast)


if __name__ == "__main__":
    main()
