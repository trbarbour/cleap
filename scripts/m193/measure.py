#!/usr/bin/env python3
"""Step M193: a reserve for the last check of "no result". PROTOCOL.md has the rules.

    python3 scripts/m193/measure.py runs DIR           # every request, limit and side; three processes
    python3 scripts/m193/measure.py time DIR REPEAT    # requests that end with the joint check, one process; REPEAT is 0 to 2
    python3 scripts/m193/measure.py pack DIR           # every record, compressed, into data/
    python3 scripts/m193/measure.py tables DIR         # the tables of the report; DIR may be scripts/m193/data

First `lake build` here."""

from __future__ import annotations

import json
import lzma
import os
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from queries import Request, requests

HERE = Path(__file__).resolve().parent
JOBS = int(os.environ.get("JOBS", "3"))
SIDES = ("command", "rest", "part")
LIMITS = (0, 200_000, 100_000, 50_000, 20_000, 10_000, 5_000)
TIMED = (200_000, 20_000)
HEAD = "import Trial\nimport Cleap.Tests.M178Tests\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
Record = dict[str, Any]


def limits(r: Request) -> tuple[int, ...]:
    """Without a limit, step M186's queries with four or more alternatives and a search that stays open aren't asked: the table takes minutes, and there is never a joint check. That step's record has them."""
    ways = r.q.split("_")[1] if "_" in r.q else "2"
    return LIMITS[1:] if r.right == "open" and int(ways) > 2 else LIMITS


def lean(out: Path, name: str, some: list[Request], limits: Callable[[Request], tuple[int, ...]], sides: tuple[str, ...]) -> list[Record]:
    """What Lean says. A file that was finished before isn't run again."""
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    seen: set[str] = set()
    body = ""
    for r in some:
        body += r.declared if r.q not in seen else ""
        seen.add(r.q)
        body += "".join(f'm193 "{r.key}" {limit} "{",".join(sides)}" {r.asked}\n' for limit in limits(r))
    path.write_text(HEAD + body)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.removeprefix("M193\t")) for x in ran.stdout.splitlines() if x.startswith("M193\t")]
    assert len(got) == sum(len(limits(r)) for r in some) * len(sides), path
    write(done, got)
    return got


def runs(out: Path) -> None:
    by_query: dict[str, list[Request]] = defaultdict(list)
    for r in requests():
        by_query[r.q].append(r)
    groups = list(by_query.values())
    with ThreadPoolExecutor(JOBS) as pool:
        rs = [x for part in pool.map(lambda i: lean(out, f"s{i:03}", groups[i], limits, SIDES), range(len(groups))) for x in part]
    write(out / "runs.jsonl", rs)
    print(f"{len(rs)} records")


def timed(out: Path, repeat: int) -> None:
    some = [r for r in requests() if r.right == "no"]
    sides = SIDES[repeat:] + SIDES[:repeat]
    lean(out, f"warm{repeat}", some[:1], lambda _: TIMED[:1], sides)
    write(out / f"time-{repeat}.jsonl", lean(out, f"t{repeat}", some, lambda _: TIMED, sides))


def write(path: Path, rs: Iterable[Record]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rs))


def records(directory: Path, name: str) -> list[Record]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    for name in ("runs", *(f"time-{k}" for k in range(3))):
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Reading


def text(r: Record) -> str:
    return "\n".join(m["text"] for m in r["said"])


def verdict(r: Record) -> str:
    if any(m["error"] for m in r["said"]):
        return "open"
    at = text(r).find("asked the query's table")
    said = text(r)[at:].split("\n", 1)[1] if at >= 0 else text(r)
    return "yes" if said.startswith("has a result") else "no" if said.startswith("no result") else "open"


def of(r: Record, kind: str) -> list[Record]:
    return [p for p in r["parts"] if p["piece"].split()[0] == kind]


def why(r: Record) -> str:
    """Why the fast way had no answer: the first of these that fits. The table comes after it in any case."""
    if not r["parts"] or r["parts"][0]["piece"] == "table":
        return "the request wasn't read in time"
    for p in of(r, "joint"):
        if p["ended"] != "accepted":
            return f"joint check: {p['ended'].split(' (')[0]}"
    ends = [p["ended"] for p in of(r, "way")]
    if cut := [e for e in ends if e.startswith("the fast way used up")]:
        return f"{len(cut)} of the finds not checked: the alternatives' heartbeats were used up"
    if any(e.startswith("the fast search reached") for e in ends):
        return "a search ended at a limit of its own"
    return "a check in an alternative: " + next((e for e in ends if e not in ("yes", "no")), "none")


def thousand(n: float) -> str:
    return f"{n / 1000:,.0f}"


def over(p: Record) -> int:
    used, allowed = p["used"], p["allowed"]
    return max(0, used - allowed) if allowed else 0


def tables(out: Path) -> None:
    every = {r.key: r for r in requests()}
    rs = records(out, "runs")
    at = {(r["key"], r["limit"], r["side"]): r for r in rs}
    keys = list(every)
    # A query that was asked without a limit before `limits` was written has those records too, and they aren't used.
    at = {(k, n, s): r for (k, n, s), r in at.items() if n in limits(every[k])}
    assert len(at) == sum(len(limits(every[k])) for k in keys) * len(SIDES)
    # Step M186's record is from before the second search, so an answer at the default limit counts first.
    old = {r["key"]: r for r in records(HERE.parent / "m186" / "data", "shares") if r["limit"] == 0 and r["side"] == "command"}
    without = {k: next((v for v in map(verdict, [at[k, 0, "command"]] if (k, 0, "command") in at else [at[k, 200_000, "command"], old[k]]) if v != "open"), "open") for k in keys}
    runs_ = [(k, n) for k in keys for n in limits(every[k])]

    def having(n: int, ks: list[str]) -> list[str]:
        return [k for k in ks if (k, n) in set(runs_)]

    wrong = [k for k, r in at.items() if verdict(r) != "open" and every[k[0]].right != "open" and verdict(r) != every[k[0]].right]
    other = [(k, n) for k, n in runs_ if text(at[k, n, "command"]) != text(at[k, n, "rest"])]
    print(f"{len(keys)} requests, {len(LIMITS)} limits (0 is none), {len(rs)} runs\nwrong replies: {wrong}\n`rest` has another text than the command: {other}")
    lost = [(k, n) for k, n in runs_ if verdict(at[k, n, "rest"]) != "open" == verdict(at[k, n, "part"])]
    turned = [(k, n) for k, n in runs_ if "open" != verdict(at[k, n, "rest"]) != verdict(at[k, n, "part"]) != "open"]
    print(f"lost by `part`: {lost}; another verdict: {turned}")

    print("\n## Answered\n")
    for g in dict.fromkeys(r.group for r in every.values()):
        ks = [k for k in keys if every[k].group == g]
        print(f"{g}, {len(ks)} requests: " + "; ".join(f"{n:,}: " + " -> ".join(str(sum(verdict(at[k, n, s]) != "open" for k in having(n, ks))) for s in SIDES[1:]) for n in LIMITS))
    for n in LIMITS:
        if gains := [k for k in having(n, keys) if verdict(at[k, n, "rest"]) == "open" != verdict(at[k, n, "part"])]:
            print(f"gained at {n:,}, {len(gains)}: {', '.join(gains)}")

    print("\n## Why a request has no answer that has one without a limit\n")
    for n in LIMITS[1:]:
        for s in SIDES[1:]:
            missing = [k for k in keys if without[k] != "open" == verdict(at[k, n, s])]
            print(f"{n:,}, {s}: {len(missing)}")
            for reason, c in Counter(why(at[k, n, s]) for k in missing).most_common():
                print(f"  {c:3} {reason}")

    print("\n## The place of the one expensive alternative: answers with `rest` -> `part`\n")
    for n in LIMITS[1:]:
        line = []
        for place in ("first", "middle", "last"):
            ks = [k for k in keys if every[k].right == "no" and where(k) == place]
            line.append(f"{place} {sum(verdict(at[k, n, 'rest']) != 'open' for k in ks)} -> {sum(verdict(at[k, n, 'part']) != 'open' for k in ks)} of {len(ks)}")
        print(f"{n:,}: " + ", ".join(line))

    print("\n## What the parts use, in thousands of heartbeats\n")
    for n in LIMITS:
        for s in SIDES[1:]:
            some = [at[k, n, s] for k in having(n, keys)]
            ways, joints, tabled = ([p for x in some for p in of(x, kind)] for kind in ("way", "joint", "table"))
            before = [sum(p["used"] for p in of(x, "way")) for x in some if of(x, "joint")]
            print(f"{n:,}, {s}: {len(ways)} alternatives, most {thousand(max(p['used'] for p in ways))}, {sum(over(p) > 0 for p in ways)} over by up to {thousand(max(map(over, ways)))}")
            print(f"  joint: {len(joints)}, {dict(Counter(p['ended'].split(' (')[0] for p in joints))}; allowed at least {thousand(min((p['allowed'] for p in joints), default=0))}, used at most {thousand(max((p['used'] for p in joints), default=0))}, over by up to {thousand(max(map(over, joints), default=0))}; the kernel's own count {thousand(max((p['kernel'] for p in joints), default=0))} of {thousand(max((p['kernelAllowed'] for p in joints), default=0))}; the alternatives before it used up to {thousand(max(before, default=0))}")
            print(f"  table: {len(tabled)}, {sum(p['ended'] == 'a reply' for p in tabled)} with a reply, left for it at least {thousand(min((p['allowed'] for p in tabled), default=0))}, used up to {thousand(max((p['used'] for p in tabled), default=0))}")

    print("\n## The bound\n")
    for s in SIDES[1:]:
        gaps = []
        for k in keys:
            for n in LIMITS[1:]:
                fast, one = n * 1000 // 4, at[k, n, s]
                ways, joint = of(one, "way"), of(one, "joint")
                if joint:
                    bound = fast + (len(ways) + 1) * (fast // len(ways)) + sum(map(over, ways + joint))
                    gaps.append(sum(p["used"] for p in ways + joint) / bound)
        print(f"{s}: with a joint check the parts used at most {max(gaps):.0%} of the bound, in {len(gaps)} runs")

    if list(out.glob("time-*")):
        times(out, every, at)
    if wrong or lost or turned or any(n in (0, 200_000) for _, n in other):
        sys.exit("STOP")


def where(key: str) -> str:
    """The place of the expensive alternative of a query, by its name."""
    match key.split("(")[0].split("_"):
        case [_, ways, place] if len(place) == 1:
            return {0: "first", int(ways) - 1: "last"}.get(int(place), "middle")
        case _:
            return "all"


def times(out: Path, every: dict[str, Request], at: dict[tuple[str, int, str], Record]) -> None:
    got: dict[tuple[str, int, str], list[int]] = defaultdict(list)
    for k in range(3):
        for r in records(out, f"time-{k}"):
            got[r["key"], r["limit"], r["side"]].append(r["us"])
    ms = {t: statistics.median(xs) / 1000 for t, xs in got.items()}
    print("\n## Times, medians of three, quiet\n")
    for n in TIMED:
        ks = [k for k in every if (k, n, "rest") in ms]
        print(f"{n:,}, {len(ks)} requests: " + "; ".join(f"{s} middle {statistics.median(ms[k, n, s] for k in ks):.0f} ms, most {max(ms[k, n, s] for k in ks):.0f} ms, all {sum(ms[k, n, s] for k in ks) / 1000:.1f} s" for s in SIDES))
        slow = [(ms[k, n, "part"] - ms[k, n, "rest"], k) for k in ks]
        print("  more than 100 ms slower: " + (", ".join(f"{k} {ms[k, n, 'rest']:.0f} -> {ms[k, n, 'part']:.0f}" for d, k in sorted(slow, reverse=True) if d > 100) or "none") + f"; more than 100 ms faster: {sum(d < -100 for d, _ in slow)}")


def main(args: list[str]) -> None:
    kinds: dict[str, Callable[[Path], None]] = {"runs": runs, "pack": pack, "tables": tables}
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
