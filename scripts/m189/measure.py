#!/usr/bin/env python3
"""Step M189: `(changing := x)` for queries with choices, with and without the second search. PROTOCOL.md has the rules.

    python3 scripts/m189/measure.py draw DIR          # writes desks.in, once, before the measurement
    python3 scripts/m189/measure.py lines DIR         # step M180's 336 requests, every input and side; three processes
    python3 scripts/m189/measure.py desks DIR         # the new desks, every input and side; three processes
    python3 scripts/m189/measure.py time DIR REPEAT   # the requests with a "no", one process; REPEAT is 0 to 2
    python3 scripts/m189/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m189/measure.py tables DIR        # judges every line without Lean, and prints the report's tables; DIR may be scripts/m189/data

First `lake build` here."""

from __future__ import annotations

import importlib.util
import json
import lzma
import random
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from queries import POINTS, Desk, Point, desks

HERE = Path(__file__).resolve().parent
JOBS = 3
SEED = 189
SIDES = ("command", "plain", "retry", "whole")
TIMED = ("plain", "retry", "whole")
FAR = 160
"""A number of an input is looked for up to here. Beyond, no guard of any request changes any more."""
HEAD = "import Trial\nopen Cleap.Std\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\n"
Record = dict[str, Any]
Ways = Callable[[Point], frozenset[int]]


def step(name: str, file: str = "measure") -> Any:
    path = HERE.parent / name / f"{file}.py"
    mine = sys.modules.pop("queries", None)
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(f"{name}_{file}", path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    sys.modules.pop("queries", None)
    if mine:
        sys.modules["queries"] = mine
    return module


@dataclass(frozen=True)
class Request:
    group: str
    key: str
    query: str
    declared: str
    lean: str
    names: tuple[str, ...]
    today: Point
    truths: tuple[Ways, ...]
    """What may be right: both, where nobody knows whether the hard guards of a desk can hold."""


def recorded() -> list[Request]:
    """Step M180's requests of queries with choices. A query's declaration stands before its first request."""
    out = []
    for a in step("m180", "run").asks():
        if a.count > 1:
            out.append(Request(a.group, a.key, a.key.split()[0], a.declared, a.lean, a.names, a.today, (a.ways,)))
    return out


def new() -> list[Request]:
    return [Request(d.group, f"{d.name} {p[0]} {p[1]}", d.name, d.declared() if p == POINTS[0] else "", d.asked(p), ("need", "cap"), p, tuple(d.truths())) for d in desks() for p in POINTS]


# The new desks


def draw(out: Path) -> None:
    dice = random.Random(SEED)
    lines = []
    for i in range(12):
        k, p, q = dice.choice((3, 4, 5, 7, 8, 9, 11, 13)), dice.randrange(10**9, 10**13), dice.randrange(10**9, 10**13)
        s = dice.randrange(10**9, 10**14)
        lines.append((f"trap{i}", "trap", "no", f"k = {k}", f"{-p},{-q},0:{s};{k},{-3 * k},1:-3;0,0,-1:1;{-k},{3 * k},1:0"))
    m182, m182a = step("m182"), step("m182a")
    every = m182.lines(out)
    said = {r["key"]: r for r in m182a.records("m182a", "misses")}
    for i, key in enumerate(sorted(dice.sample(sorted(said), 24))):
        end = {"y": "yes", "n": "no", "-": "open"}[m182a.verdict(said[key])]
        lines.append((f"drawn{i}", "drawn", end, key, every[key].split("\t")[1]))
    for x in (HERE.parent / "m186" / "slow.in").read_text().splitlines():
        name, end, source, guards = x.split("\t")
        lines.append((f"long_{name}", "long", end, source, guards))
    (HERE / "desks.in").write_text("".join("\t".join(x) + "\n" for x in lines))
    print(Counter((x[1], x[2]) for x in lines))


# The runs


def lean(out: Path, name: str, some: list[Request], sides: tuple[str, ...]) -> list[Record]:
    """What Lean says. A file that was finished before isn't run again."""
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    path.write_text(HEAD + "".join(f'{r.declared}m189 "{r.key}" {len(r.names)} "{",".join(sides)}" {r.lean}\n' for r in some))
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.removeprefix("M189\t")) for x in ran.stdout.splitlines() if x.startswith("M189\t")]
    assert len(got) == sum(len(r.names) for r in some) * len(sides), path
    write(done, got)
    return got


def blocks(rs: list[Request]) -> list[list[Request]]:
    """The requests of one query, together: the first of them may declare it."""
    by: dict[str, list[Request]] = defaultdict(list)
    for r in rs:
        by[r.query].append(r)
    return list(by.values())


def count(out: Path, name: str, rs: list[Request]) -> None:
    parts = blocks(rs)
    with ThreadPoolExecutor(JOBS) as pool:
        got = [x for xs in pool.map(lambda i: lean(out, f"{name}{i:03}", parts[i], SIDES), range(len(parts))) for x in xs]
    write(out / f"{name}.jsonl", got)
    print(f"{name}: {len(rs)} requests, {len(got)} records")


def timed(out: Path, repeat: int) -> None:
    """In one process: the requests with a "no" of step M180's queries that aren't random, and two of each desk."""
    some = [r for r in recorded() if r.group in ("ride", "boxes", "pairUp", "eight", "stops")] + [r for r in new() if r.today in POINTS[:2]]
    some = [r for r in some if not all(w(r.today) for w in r.truths)]
    sides = TIMED[repeat:] + TIMED[:repeat]
    lean(out, f"warm{repeat}", some[:1], sides)
    write(out / f"time-{repeat}.jsonl", lean(out, f"t{repeat}", some, sides))


def write(path: Path, rs: Iterable[Record]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rs))


def records(directory: Path, name: str) -> list[Record]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    for name in ("lines", "desks", *(f"time-{k}" for k in range(3))):
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Judging, without Lean


def at(r: Request, place: int, n: int, ways: Ways) -> frozenset[int]:
    return ways((*r.today[:place], n, *r.today[place + 1 :]))


def nearest(r: Request, place: int, up: bool, ways: Ways) -> int | None:
    today = r.today[place]
    return next((n for n in (range(today + 1, FAR + 1) if up else range(today - 1, -1, -1)) if at(r, place, n, ways)), None)


def right(r: Request, place: int, up: bool, said: Record, ways: Ways) -> bool:
    """Whether everything that is said holds."""
    n, today = nearest(r, place, up, ways), r.today[place]
    works = said["way"] is not None and (said["n"] > today) == up and said["way"] in at(r, place, said["n"], ways)
    least = said["least"] is None or n is None or (said["least"] <= n if up else n <= said["least"])
    match said["kind"]:
        case "exactly":
            return works and said["n"] == n
        case "enough":
            return works and least and bool(said["open_"])
        case "atLeast":
            return least and said["least"] is not None and bool(said["open_"])
        case "never":
            return n is None
        case "undecided":
            return bool(said["open_"])
        case _:
            return False


def falsified(said: Record) -> list[Record]:
    """Wrong answers made from an exact one."""
    if said["kind"] == "never":
        return [{**said, "kind": "exactly", "n": 1, "way": 0}]
    if said["kind"] != "exactly":
        return []
    return [{**said, "n": said["n"] + d} for d in (1, -1)] + [{**said, "kind": "never"}]


def change(a: Record, b: Record, up: bool) -> str:
    """What the second answer has over the first, in one direction."""
    if a["kind"] == b["kind"] and all(a[x] == b[x] for x in ("n", "least")):
        return "same" if a["way"] == b["way"] else "another alternative"
    sharp = ("exactly", "never")
    if a["kind"] in sharp:
        return "LOST"
    old = None if a["n"] is None else a["n"]
    if b["kind"] == "never":
        return "newly proved: no number helps"
    if b["kind"] == "exactly":
        if old is None:
            return "a first witness, and proved the nearest"
        return "the same witness, newly proved the nearest" if old == b["n"] else "a nearer witness, and proved the nearest"
    if b["n"] is not None and old is None:
        return "a first witness, still open"
    if b["n"] is not None and old is not None and b["n"] != old:
        return "a nearer witness, still open" if (b["n"] < old) == up else "LOST"
    if b["n"] is None and old is not None:
        return "LOST"
    if b["least"] is None or (a["least"] is not None and (b["least"] < a["least"]) == up):
        return "LOST"
    return "a sharper bound, still open"


def judged(title: str, rs: list[Request], got: list[Record]) -> bool:
    by = {(x["key"], x["input"], x["side"]): x for x in got}
    assert len(by) == len(got) == sum(len(r.names) for r in rs) * len(SIDES)
    wrong: list[str] = []
    kinds: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    diff: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    named: dict[str, list[str]] = defaultdict(list)
    said: Counter[str] = Counter()
    made = caught = copies = 0
    for r in rs:
        fits = list(r.truths)
        for i in range(len(r.names)):
            place = len(r.names) - 1 - i  # Lean counts the inputs from the last one
            sides = {s: by[r.key, i, s] for s in SIDES}
            assert len({x["said"] for x in sides.values()}) == 1, r.key
            first = sides["command"]
            said[first["said"]] += 1
            if first["said"] in ("yes", "no"):
                fits = [w for w in fits if bool(w(r.today)) == (first["said"] == "yes")]
            if first["said"] != "no":
                continue
            assert first["name"] == r.names[place] and first["today"] == r.today[place]
            copies += {**first, **dict.fromkeys(("side", "us", "beats"))}["line"] == sides["plain"]["line"]
            for up in (True, False):
                d = "up" if up else "less"
                for s in SIDES[1:]:
                    x = sides[s][d]
                    kinds[r.group, s][x["kind"]] += 1
                    fits = [w for w in fits if right(r, place, up, x, w)]
                    if not fits:
                        wrong.append(f"{r.key}, {r.names[place]}, {d}, {s}: {x}")
                        fits = list(r.truths)
                    if s == "retry" and len(r.truths) == 1:
                        bad = falsified(x)
                        made += len(bad)
                        caught += sum(not right(r, place, up, b, r.truths[0]) for b in bad)
                for a, b in (("plain", "retry"), ("retry", "whole")):
                    c = change(sides[a][d], sides[b][d], up)
                    diff[r.group, f"{a} -> {b}"][c] += 1
                    if c != "same" and (c == "LOST" or a == "retry"):
                        named[f"{a} -> {b}, {c}"].append(f"{r.key} {r.names[place]} {d}")
        if not fits:
            wrong.append(f"{r.key}: the plain reply")
    lines = sum(len(r.names) for r in rs)
    changed = sum(by[r.key, i, "plain"].get("line") != by[r.key, i, "retry"].get("line") for r in rs for i in range(len(r.names)))
    print(f"## {title}\n\n{len(rs)} requests, {lines} lines about an input: {dict(said)}; the copy's line is the command's in {copies} of {said['no']}\nlines that the retry changes: {changed}")
    print("\ndirections:")
    for (g, which), found in kinds.items():
        print(f"  {g:7} {which:6} " + ", ".join(f"{k} {found[k]}" for k in sorted(found)))
    print("\nwhat changes:")
    for (g, pair), found in sorted(diff.items(), key=lambda x: x[0][1]):
        if rest := {k: n for k, n in found.items() if k != "same"}:
            print(f"  {g:7} {pair}: {rest}, same {found['same']}")
    for k, xs in named.items():
        print(f"  {k}: {', '.join(xs)}")
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]) + f"\nwrong answers made from right ones: {made}, noticed {caught}\n")
    return not wrong and not any("LOST" in k for k in named if k.startswith("plain")) and copies == said["no"]


def times(out: Path) -> None:
    us: dict[tuple[str, int, str], list[int]] = defaultdict(list)
    beats: dict[tuple[str, int, str], int] = {}
    searches: dict[tuple[str, int, str], int] = {}
    for k in range(3):
        for r in records(out, f"time-{k}"):
            if r["said"] == "no":
                t = r["key"], r["input"], r["side"]
                us[t].append(r["us"])
                beats[t] = r["beats"]
                searches[t] = sum(r["up"]["searches"]) + sum(r["less"]["searches"])
    group = {r.key: r.group for r in [*recorded(), *new()]}
    ms = {t: statistics.median(xs) / 1000 for t, xs in us.items()}
    keys = sorted({t[:2] for t in ms})
    print("## Times: the line about one input, medians of three, ms\n")
    for g in dict.fromkeys(group[k] for k, _ in keys):
        ks = [k for k in keys if group[k[0]] == g]
        print(f"  {g:7} {len(ks):3} lines: " + "; ".join(f"{s} middle {statistics.median(ms[*k, s] for k in ks):.0f}, most {max(ms[*k, s] for k in ks):.0f}, all {sum(ms[*k, s] for k in ks) / 1000:.1f} s, {sum(searches[*k, s] for k in ks)} searches, {sum(beats[*k, s] for k in ks) / 10**6:.0f} million heartbeats" for s in TIMED))
    for s in ("retry", "whole"):
        slow = sorted(((ms[*k, s] - ms[*k, "plain"], k) for k in keys), reverse=True)
        print(f"\n{s}: more than 100 ms slower than plain: " + (", ".join(f"{k[0]} input {k[1]} {ms[*k, 'plain']:.0f} -> {ms[*k, s]:.0f}" for d, k in slow if d > 100) or "none") + f"\n  more than 100 ms faster: {sum(d < -100 for d, _ in slow)}")


def compared(out: Path) -> bool:
    """Whether the command says today what step M180's record has. The record's file isn't touched."""
    old = {(r["key"], i["input"]): i for r in map(json.loads, (HERE.parent / "m180" / "runs.jsonl").read_text().splitlines()) for i in r["inputs"]}
    now = {(r["key"], r["input"]): r for r in records(out, "lines") if r["side"] == "command" and r["said"] == "no"}
    same = [t for t in now if t in old and all(old[t][d][f] == now[t][d][f] for d in ("up", "less") for f in ("kind", "n", "least", "way", "searches"))]
    other, added = sorted(t for t in now if t in old and t not in same), sorted(t for t in now if t not in old)
    print(f"## Step M180's record\n\n{len(same)} lines as recorded, with the same number of searches; others: {other}; without a record, because the plain reply was open then: {added}\n")
    return not other


def tables(out: Path) -> None:
    good = [judged("Step M180's requests", recorded(), records(out, "lines")), judged("The new desks", new(), records(out, "desks")), compared(out)]
    if list(out.glob("time-*")):
        times(out)
    if not all(good):
        sys.exit("STOP: a line is wrong, lost, or not the command's")


def main(args: list[str]) -> None:
    kinds: dict[str, Callable[[Path], None]] = {"draw": draw, "lines": lambda d: count(d, "lines", recorded()), "desks": lambda d: count(d, "desks", new()), "pack": pack, "tables": tables}
    match args:
        case [kind, d] if kind in kinds:
            Path(d).mkdir(parents=True, exist_ok=True)
            kinds[kind](Path(d).resolve())
        case ["time", d, ("0" | "1" | "2") as repeat]:
            timed(Path(d).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
