#!/usr/bin/env python3
"""Step M197: heartbeats for the check of a found result. PROTOCOL.md has the rules.

    python3 scripts/m197/measure.py draw DIR           # writes values.in, once: the numbers that are asked for
    python3 scripts/m197/measure.py before DIR         # step M193's requests with the command's rule
    python3 scripts/m197/measure.py after DIR          # the same with this step's
    python3 scripts/m197/measure.py new DIR            # the new requests, every side
    python3 scripts/m197/measure.py time DIR REPEAT    # one process; REPEAT is 0 to 2
    python3 scripts/m197/measure.py pack DIR           # every record, compressed, into data/
    python3 scripts/m197/measure.py section5 DIR       # step M193's section 5 again, from `before`
    python3 scripts/m197/measure.py tables DIR         # the tables of the report; DIR may be scripts/m197/data

First `lake build` here. JOBS is the number of processes. A file that is finished isn't run again."""

from __future__ import annotations

import importlib.util
import json
import lzma
import os
import random
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
JOBS = int(os.environ.get("JOBS", "3"))
SIDES = ("command", "left", "share")
LIMITS = (200_000, 100_000, 50_000, 20_000, 10_000, 5_000)
SEED = 197
HEAD = "import Trial\nimport Cleap.Tests.M178Tests\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
RUNS = ("before", "after", "new")
Record = dict[str, Any]


def load(name: str, path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


Q = load("m197_queries", HERE / "queries.py")
M193 = load("m193_measure", HERE.parent / "m193" / "measure.py")
text, verdict, records, write, thousand, over = M193.text, M193.verdict, M193.records, M193.write, M193.thousand, M193.over


# The runs


def lean(out: Path, name: str, some: list[Any], limits: tuple[int, ...], sides: tuple[str, ...]) -> list[Record]:
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    seen: set[str] = set()
    body = ""
    for r in some:
        body += r.declared if r.q not in seen else ""
        seen.add(r.q)
        body += "".join(f'm197 "{r.key}" {limit} "{",".join(sides)}" {r.asked}\n' for limit in limits)
    path.write_text(HEAD + body)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.removeprefix("M197\t")) for x in ran.stdout.splitlines() if x.startswith("M197\t")]
    assert len(got) == len(some) * len(limits) * len(sides), path
    write(done, got)
    return got


def every(out: Path, name: str, some: list[Any], limits: tuple[int, ...], sides: tuple[str, ...]) -> list[Record]:
    by_query: dict[str, list[Any]] = defaultdict(list)
    for r in some:
        by_query[r.q].append(r)
    groups = list(by_query.values())
    with ThreadPoolExecutor(JOBS) as pool:
        got = [x for part in pool.map(lambda i: lean(out, f"{name}-{i:03}", groups[i], limits, sides), range(len(groups))) for x in part]
    write(out / f"{name}.jsonl", got)
    print(f"{name}: {len(got)} records")
    return got


def draw(out: Path) -> None:
    got = every(out, "draw", [q.request() for q in Q.values()], (0,), ("command",))
    lines = [f"{r['key'].split('(')[0]}\t{m[1]}\n" for r in got if (m := re.match(r"has a result: (\d+),", text(r)))]
    (HERE / "values.in").write_text("".join(lines))
    print(f"{len(lines)} of {len(got)} have a number")


def timed(out: Path, repeat: int) -> None:
    at = {(r["key"], r["limit"], r["side"]): r for name in RUNS for r in records(out, name)}
    all_ = Q.requests()
    other = {r.key for r in all_ if text(at[r.key, 20_000, "left"]) != text(at[r.key, 20_000, "share"])}
    lot = set(random.Random(SEED).sample(sorted({r.key for r in all_} - other), 20))
    sides = SIDES[repeat:] + SIDES[:repeat]
    lean(out, f"warm{repeat}", all_[:1], (20_000,), sides)
    got = lean(out, f"t{repeat}-gain", [r for r in all_ if r.key in other], (20_000,), sides) + lean(out, f"t{repeat}-lot", [r for r in all_ if r.key in lot], (200_000, 20_000), sides)
    write(out / f"time-{repeat}.jsonl", got)


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in (*RUNS, *(f"time-{k}" for k in range(3))):
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Reading


def of(r: Record, kind: str) -> list[Record]:
    return [p for p in r["parts"] if p["piece"].split()[0] == kind]


def why(r: Record) -> str:
    """Why the fast way had no answer: the first of these that fits."""
    if not r["parts"] or r["parts"][0]["piece"] == "table":
        return "the request wasn't read in time"
    for p in of(r, "joint"):
        if p["ended"] != "accepted":
            return "the final check was stopped"
    if any(p["ended"] != "accepted" for p in of(r, "found")):
        return "a result was found and not checked"
    if any(p["ended"] == "open" for p in of(r, "search")):
        return "a search ended at a limit of its own"
    return "only the table can answer, or something else"


def reasons(at: dict[tuple[str, int, str], Record], keys: list[str], sides: tuple[str, ...]) -> None:
    for n in LIMITS:
        # An answer at any limit shows that there is one.
        some = [k for k in keys if any(verdict(at[k, m, s]) != "open" for m in LIMITS for s in sides)]
        for s in sides:
            missing = [k for k in some if verdict(at[k, n, s]) == "open"]
            print(f"  {n:,}, {s}: {len(missing)} without an answer: " + "; ".join(f"{reason} {c}" for reason, c in Counter(why(at[k, n, s]) for k in missing).most_common()))


def section5(out: Path) -> None:
    rs = records(out, "before")
    at = {(r["key"], r["limit"], r["side"]): r for r in rs}
    keys = [r.key for r in Q.old()]
    old = {(r["key"], r["limit"]): r for r in records(HERE.parent / "m193a" / "data", "now")}
    print("## Step M193's requests, with the command's rule\n")
    print(f"another text of `left` than of the command: {[(k, n) for k in keys for n in LIMITS if text(at[k, n, 'left']) != text(at[k, n, 'command'])] or 'none'}")
    print(f"another verdict than in step M193A's record: {[(k, n) for k in keys for n in LIMITS if verdict(at[k, n, 'command']) != verdict(old[k, n])] or 'none'}")
    reasons(at, keys, ("left",))


def bound(r: Record, limit: int) -> tuple[int, int]:
    """What the fast way used, and the bound of `run_within`."""
    fast = limit * 1000 // 4
    ways, founds, joint, singles = (of(r, k) for k in ("search", "found", "joint", "single"))
    parts = [*ways, *founds, *joint, *singles]
    share: int = fast // int(r["ways"])
    used: int = sum(p["used"] for p in parts)
    return used, fast + (len(ways) + max(0, len(founds) - 1)) * share + sum(map(int, map(over, parts)))


def tables(out: Path) -> None:
    section5(out)
    all_ = Q.requests()
    group = {r.key: r.group for r in all_}
    at = {(r["key"], r["limit"], r["side"]): r for name in RUNS for r in records(out, name)}
    assert len(at) == len(all_) * len(LIMITS) * len(SIDES)
    runs = [(r.key, n) for r in all_ for n in LIMITS]
    right = {r.key: r.right for r in all_}
    wrong = [t for t, r in at.items() if "open" not in (verdict(r), right[t[0]]) and verdict(r) != right[t[0]]]
    lost = [(k, n) for k, n in runs if verdict(at[k, n, "left"]) != "open" == verdict(at[k, n, "share"])]
    turned = [(k, n) for k, n in runs if "open" != verdict(at[k, n, "left"]) != verdict(at[k, n, "share"]) != "open"]
    copies = [(k, n) for k, n in runs if text(at[k, n, "left"]) != text(at[k, n, "command"])]
    print(f"\n## All {len(all_)} requests\n\nwrong: {wrong or 'none'}; lost: {lost or 'none'}; another verdict: {turned or 'none'}; `left` has another text than the command: {copies or 'none'}\n")
    kind = {k: "M193" if g.startswith(("M186", "new")) else g for k, g in group.items()}
    for g in dict.fromkeys(kind.values()):
        ks = [k for k in kind if kind[k] == g]
        print(f"{g}, {len(ks)} requests: " + "; ".join(f"{n:,}: " + " -> ".join(str(sum(verdict(at[k, n, s]) != "open" for k in ks)) for s in SIDES[1:]) for n in LIMITS))
    for n in LIMITS:
        gained = [k for k in group if verdict(at[k, n, "left"]) == "open" != verdict(at[k, n, "share"])]
        texts = [k for k in group if text(at[k, n, "left"]) != text(at[k, n, "share"]) and k not in gained]
        print(f"{n:,}: gained {len(gained)}: {', '.join(gained) or 'none'}\n    another text, the same verdict, {len(texts)}: {', '.join(texts) or 'none'}")
    print("\n## Reasons, new requests\n")
    reasons(at, [r.key for r in Q.new()], SIDES[1:])
    print("\n## Reasons, all\n")
    reasons(at, list(group), SIDES[1:])

    print("\n## The table\n")
    for n in LIMITS:
        rows = [(at[k, n, "left"], at[k, n, "share"]) for k in group]
        had = [(a, b) for a, b in rows if any(p["ended"] == "a reply" for p in of(a, "table")) and verdict(a) != "open"]
        spared = sum(not of(b, "table") for _, b in had)
        still = sum(any(p["ended"] == "a reply" for p in of(b, "table")) and verdict(b) != "open" for _, b in had)
        print(f"  {n:,}: asked {sum(bool(of(a, 'table')) for a, _ in rows)} -> {sum(bool(of(b, 'table')) for _, b in rows)}; with an answer before {len(had)}, of these not needed now {spared}, the same now {still}, lost {len(had) - spared - still}")

    print("\n## What the parts use, in thousands of heartbeats\n")
    for n in LIMITS:
        for s in SIDES[1:]:
            some = [at[k, n, s] for k in group]
            ways, founds = ([p for r in some for p in of(r, kind_)] for kind_ in ("search", "found"))
            print(f"  {n:,}, {s}: {len(ways)} searches, {sum(over(p) > 0 for p in ways)} over by up to {thousand(max(map(over, ways)))}; {len(founds)} found, {dict(Counter('accepted' if p['ended'] == 'accepted' else 'stopped' for p in founds))}; the check had at least {thousand(min(p['allowed'] for p in founds))}, used at most {thousand(max(p['used'] for p in founds))}, over by up to {thousand(max(map(over, founds)))}; the kernel's own count at most {thousand(max(p['kernel'] for p in founds))} of {thousand(max(p['kernelAllowed'] for p in founds))}")

    print("\n## The bound\n")
    count = read_ways()
    for s in SIDES[1:]:
        gaps = [(used / most, k, n) for k, n in runs if of(at[k, n, s], "search") for used, most in [bound(at[k, n, s] | {"ways": count[k]}, n)]]
        assert max(gaps)[0] <= 1, max(gaps)
        plain = [sum(p["used"] for p in at[k, n, s]["parts"] if p["piece"] != "table") / (n * 1000) for k, n in runs]
        print(f"  {s}: the parts used at most {max(gaps)[0]:.0%} of it ({max(gaps)[1]} at {max(gaps)[2]:,}), in {len(gaps)} runs; at most {max(plain):.0%} of the whole limit, with what they were over")
    if list(out.glob("time-*")):
        times(out)
    if wrong or lost or turned or any(n == 200_000 for _, n in copies):
        sys.exit("STOP")


def read_ways() -> dict[str, int]:
    """The alternatives of each request that are read. Step M178's queries have two and aren't declared here."""
    return {r.key: r.declared.count("<|>") + 1 - r.declared.count("match x0") if r.declared else 2 for r in Q.requests()}


def times(out: Path) -> None:
    got: dict[tuple[str, int, str], list[int]] = defaultdict(list)
    for k in range(3):
        for r in records(out, f"time-{k}"):
            got[r["key"], r["limit"], r["side"]].append(r["us"])
    ms = {t: statistics.median(xs) / 1000 for t, xs in got.items()}
    print("\n## Times, medians of three, quiet\n")
    lot = {k for k, n, _ in ms if n == 200_000}
    for title, n, ks in (("another reply", 20_000, sorted({k for k, _, _ in ms} - lot)), ("by lot", 20_000, sorted(lot)), ("by lot", 200_000, sorted(lot))):
        print(f"{title}, {n:,}, {len(ks)} requests: " + "; ".join(f"{s} middle {statistics.median(ms[k, n, s] for k in ks):.0f} ms, most {max(ms[k, n, s] for k in ks):.0f} ms, all {sum(ms[k, n, s] for k in ks) / 1000:.1f} s" for s in SIDES))
        d = sorted(((ms[k, n, "share"] - ms[k, n, "left"], k) for k in ks), reverse=True)
        print("  more than 100 ms slower: " + (", ".join(f"{k} {ms[k, n, 'left']:.0f} -> {ms[k, n, 'share']:.0f}" for x, k in d if x > 100) or "none") + f"; more than 100 ms faster: {sum(x < -100 for x, _ in d)}")


def main(args: list[str]) -> None:
    kinds: dict[str, Callable[[Path], Any]] = {
        "draw": draw,
        "before": lambda d: every(d, "before", Q.old(), LIMITS, SIDES[:2]),
        "after": lambda d: every(d, "after", Q.old(), LIMITS, SIDES[2:]),
        "new": lambda d: every(d, "new", Q.new(), LIMITS, SIDES),
        "pack": pack,
        "section5": section5,
        "tables": tables,
    }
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
