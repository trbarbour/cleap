#!/usr/bin/env python3
"""Step M135, second part: reads the runs in DIR/*.out, or the packed DIR/runs.jsonl.

    summary.py DIR           # packs the runs into DIR/runs.jsonl, then prints the tables
    summary.py runs.jsonl    # prints the tables

A message is packed as its verdict and its way: `direct`, or the reason for asking the table."""
import json
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from pathlib import Path
from statistics import median
from typing import Literal, NamedTuple, TypedDict

STARTS = {"has a result": "yes", "certified": "no", "excluded": "no", "no result": "no", "unanswered": "open", "unattainable": "open", "limit": "limit"}
ASKED = "asked the query's table, as `#logic_neg_show` does, since "
KINDS = ("twos", "strip", "purse", "thick", "digits", "crowd", "circle", "week")


class Cost(TypedDict):
    micros: int
    beats: int


class Way(TypedDict):
    setting: str
    outcome: str
    search: Cost
    claim: Cost
    kernel: Cost
    lines: int
    bits: int


class Stages(TypedDict):
    kind: Literal["stages"]
    name: str
    read: Cost
    unknowns: int
    rows: int
    ways: list[Way]
    table: Cost
    said: str


class Timed(TypedDict):
    kind: Literal["time"]
    name: str
    command: str
    limit: int
    us: int
    verdict: str
    way: str


class Runs(NamedTuple):
    stages: list[Stages]
    timed: list[Timed]


def verdict(text: str) -> str:
    return next(v for start, v in STARTS.items() if text.startswith(start))


def unpack(line: str) -> Iterator[Stages | Timed]:
    match line.split("\t", 3):
        case ["STAGES", name, text]:
            d = json.loads(text)
            yield {"kind": "stages", "name": name, "read": d["read"], "unknowns": d["unknowns"], "rows": d["rows"], "ways": d["ways"], "table": d["table"], "said": verdict(d["said"])}
        case ["TIME", key, limit, text]:
            name, command = key.split("|")
            r = json.loads(text)
            [m] = r["said"]
            said, way = m["text"], "-"
            if not m["error"] and command != "show":
                way = "direct"
                if said.startswith(ASKED):
                    way, _, said = said.removeprefix(ASKED).partition(":\n")
            result = verdict(said) if not m["error"] else "limit" if "heartbeats" in said or "recursion depth" in said else "ERROR " + said
            yield {"kind": "time", "name": name, "command": command, "limit": int(limit), "us": r["us"], "verdict": result, "way": way}


def load(path: Path) -> Runs:
    if path.is_dir():
        every = [x for f in sorted(path.glob("*.out")) for line in f.read_text().splitlines() for x in unpack(line)]
        path = path / "runs.jsonl"
        path.write_text("".join(json.dumps(x, ensure_ascii=False, separators=(",", ":")) + "\n" for x in every))
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    return Runs([r for r in rows if r["kind"] == "stages"], [r for r in rows if r["kind"] == "time"])


def ms(xs: Iterable[int]) -> str:
    ys = [x / 1000 for x in xs]
    return f"median {median(ys):.0f}, most {max(ys):.0f}" if ys else "none"


def commands(runs: Runs) -> None:
    by: dict[tuple[str, int], dict[str, Timed]] = defaultdict(dict)
    for r in runs.timed:
        by[r["name"], r["limit"]][r["command"]] = r
    for r in runs.timed:
        assert not r["verdict"].startswith("ERROR"), r
    for limit in sorted({limit for _, limit in by}, reverse=True):
        print(f"\n== the commands with the heartbeat limit {limit}, times in ms")
        for kind in KINDS:
            some = {n: x for (n, m), x in by.items() if m == limit and n.split(":")[0] == kind}
            for c in ("show", "find", "table"):
                xs = [x[c] for x in some.values() if c in x]
                if xs:
                    said = Counter(x["verdict"] for x in xs)
                    print(f"  {kind:7} {c:5} {len(xs):3}: " + ", ".join(f"{k} {said[k]}" for k in ("yes", "no", "open", "limit") if said[k]) + f"; {ms(x['us'] for x in xs)}")
            ways = Counter(x["find"]["way"] for x in some.values() if "find" in x)
            if ways:
                print("          find: " + ", ".join(f"{w} {c}" for w, c in ways.most_common()))
        for n in dict.fromkeys(n for n, m in by if m == limit):
            show, other = by[n, limit]["show"], next(x for c, x in by[n, limit].items() if c != "show")
            a, b = show["verdict"], other["verdict"]
            assert {a, b} != {"yes", "no"}, n
            if a in ("yes", "no") and b != a:
                print(f"  LOST {n}: show {a}, {other['command']} {b}")
            if a == "limit" and b != "limit":
                print(f"  only {other['command']} replies, {b}: {n} ({other['way']})")


def paired(runs: Runs) -> None:
    print("\n== the usual limit, each request: `find` minus `show` in ms")
    by: dict[str, dict[str, Timed]] = defaultdict(dict)
    for r in runs.timed:
        if r["limit"] == 200_000:
            by[r["name"]][r["command"]] = r
    for kind in KINDS[:-1]:
        some = [x for n, x in by.items() if n.split(":")[0] == kind]
        for word, direct in (("answers", True), ("misses", False)):
            xs = [(x["find"]["us"] - x["show"]["us"]) / 1000 for x in some if (x["find"]["way"] == "direct") == direct]
            if xs:
                print(f"  {kind:7} {len(xs):3} {word}: median {median(xs):.0f}, most {max(xs):.0f}, more than 100 ms slower {sum(x > 100 for x in xs)}")


def parts(runs: Runs) -> None:
    print("\n== the parts, with the command's own limits; thousands of heartbeats")
    for kind in KINDS[:-1]:
        some = [s for s in runs.stages if s["name"].startswith(kind + ":")]
        for word, hit in (("answers", True), ("misses", False)):
            xs = [(s, s["ways"][0]) for s in some if (s["ways"][0]["outcome"] in ("yes", "no")) == hit]
            if xs:
                fast = [s["read"]["beats"] + w["search"]["beats"] + w["claim"]["beats"] for s, w in xs]
                print(f"  {kind:7} {len(xs):3} {word}: ms: read {ms(s['read']['micros'] for s, _ in xs)}; search {ms(w['search']['micros'] for _, w in xs)}; kernel {ms(w['kernel']['micros'] for _, w in xs if hit)}; "
                      f"table {ms(s['table']['micros'] for s, _ in xs)}. Beats: before the table at most {max(fast)}, the table at most {max(s['table']['beats'] for s, _ in xs)}")


def settings(runs: Runs) -> None:
    print("\n== the settings: answers, of them not with the usual limits, and lost; misses that the table answers; misses of both")
    for i, first in enumerate(runs.stages[0]["ways"]):
        rows = [(s, s["ways"][i]["outcome"], s["ways"][0]["outcome"]) for s in runs.stages]
        answers = [s for s, now, _ in rows if now in ("yes", "no")]
        for s in answers:
            assert s["said"] not in ("yes", "no") or s["said"] == s["ways"][i]["outcome"], s["name"]
        gained = sum(now in ("yes", "no") and usual not in ("yes", "no") for _, now, usual in rows)
        lost = sum(now not in ("yes", "no") and usual in ("yes", "no") for _, now, usual in rows)
        misses = [s for s, now, _ in rows if now not in ("yes", "no")]
        causes = Counter(now.rsplit(".", 1)[-1] for _, now, _ in rows if now not in ("yes", "no"))
        table = sum(s["said"] in ("yes", "no") for s in misses)
        print(f"  {first['setting']:12} {len(answers):3} +{gained} -{lost}; table answers {table} of {len(misses)} misses, neither {len(misses) - table}; causes {dict(causes)}; "
              f"all parts at most {max(s['read']['beats'] + s['ways'][i]['search']['beats'] + s['ways'][i]['claim']['beats'] + s['table']['beats'] for s in misses) if misses else 0} thousand heartbeats at a miss")


def sums(runs: Runs) -> None:
    print("\n== the kernel's check of a derivation, by the longest number in it")
    for setting in ("usual", "long"):
        xs = [(w["bits"], w["kernel"]["micros"], w["lines"], s["name"]) for s in runs.stages for w in s["ways"] if w["setting"] == setting and w["outcome"] == "no"]
        for low, high in ((0, 64), (64, 256), (256, 512), (512, 1100)):
            some = [x for x in xs if low <= x[0] < high]
            if some:
                worst = max(some, key=lambda x: x[1])
                print(f"  {setting:6} {low:4} to {high:4} bits: {len(some):3} derivations of up to {max(x[2] for x in some)} lines; ms: {ms(x[1] for x in some)} ({worst[3]}, {worst[0]} bits)")


def main() -> None:
    runs = load(Path(sys.argv[1]))
    print(f"{len(runs.stages)} requests in parts, {len(runs.timed)} commands")
    commands(runs)
    paired(runs)
    parts(runs)
    settings(runs)
    sums(runs)


if __name__ == "__main__":
    main()
