#!/usr/bin/env python3
"""Step M186: what each alternative of a query with choices spends. PROTOCOL.md has the rules.

    python3 scripts/m186/measure.py shares DIR         # every request and limit: the command, its private copy, and the copy with the other policy; three processes
    python3 scripts/m186/measure.py time DIR REPEAT    # some of them, one process; REPEAT is 0 to 2
    python3 scripts/m186/measure.py pack DIR           # every record, compressed, into data/
    python3 scripts/m186/measure.py tables DIR         # the tables of the report; DIR may be scripts/m186/data

First `lake build` here."""

from __future__ import annotations

import json
import lzma
import random
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from queries import ENDS, Query, asked

HERE = Path(__file__).resolve().parent
JOBS = 3
SIDES = ("command", "equal", "remaining")
LIMITS = (0, 200_000, 100_000, 50_000, 20_000, 10_000)
HEAD = "import Trial\nimport Cleap.Tests.M178Tests\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
Record = dict[str, Any]


@dataclass(frozen=True)
class Request:
    key: str
    group: str
    q: str
    declared: str
    need: int
    right: str


def places(ways: int) -> list[int]:
    return sorted({0, ways // 2, ways - 1})


def of(group: str, q: Query, needs: tuple[int, ...]) -> list[Request]:
    return [Request(f"{q.name}({n})", group, q.name, q.declared(), n, q.right(n)) for n in needs]


def requests() -> list[Request]:
    """One slow alternative among 2, 4 and 8 at the first, a middle and the last place; all of them slow; step M178's `stops` and `halts`; and slow alternatives that weren't tried before the run."""
    dice = random.Random(186)
    out = []
    for slow in ("yes", "no", "open"):
        for ways in (2, 4, 8):
            for p in places(ways):
                out += of("one slow", Query(slow, ways, (p,)), (4, 6))
            out += of("all slow", Query(slow, ways, tuple(range(ways))), (6,))
    for name, need, right in (("stops", 4, "yes"), ("stops", 6, "open"), ("halts", 5, "yes"), ("halts", 6, "open")):
        out.append(Request(f"{name}({need})", "tests", f"Cleap.Tests.M178Tests.{name}", "", need, right))
    for slow in ENDS:
        if slow.startswith("held"):
            for ways in (4, 8):
                out += of("held", Query(slow, ways, (dice.randrange(ways),)), (6,))
    return out


def lean(out: Path, name: str, some: list[Request], limits: tuple[int, ...], sides: str) -> list[Record]:
    path = out / f"{name}.lean"
    seen: set[str] = set()
    body = ""
    for r in some:
        body += r.declared if r.q not in seen else ""
        seen.add(r.q)
        body += "".join(f'm186 "{r.key}" {limit} "{sides}" {asked(r.q, r.need)}\n' for limit in limits)
    path.write_text(HEAD + body)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.removeprefix("M186\t")) for x in ran.stdout.splitlines() if x.startswith("M186\t")]
    assert len(got) == len(some) * len(limits) * len(sides.split(",")), path
    return got


def shares(out: Path) -> None:
    by_query: dict[str, list[Request]] = defaultdict(list)
    for r in requests():
        by_query[r.q].append(r)
    groups = list(by_query.values())
    with ThreadPoolExecutor(JOBS) as pool:
        rs = [x for part in pool.map(lambda i: lean(out, f"s{i:03}", groups[i], LIMITS, ",".join(SIDES)), range(len(groups))) for x in part]
    write(out / "shares.jsonl", rs)


def timed(out: Path, repeat: int) -> None:
    """The requests with four alternatives, at a quarter of the command's limit, and at that limit those that a single alternative decides."""
    some = [r for r in requests() if r.group == "tests" or f"_4_" in r.key]
    sides = SIDES[repeat:] + SIDES[:repeat]
    lean(out, f"warm-{repeat}", some[:1], (200_000,), ",".join(sides))
    write(out / f"time-{repeat}.jsonl", [*lean(out, f"t{repeat}", some, (50_000,), ",".join(sides)), *lean(out, f"d{repeat}", [r for r in some if r.right != "open"], (200_000,), ",".join(sides))])


def write(path: Path, rs: Iterable[Record]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rs))


def records(directory: Path, name: str) -> list[Record]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    for name in ("shares", *(f"time-{k}" for k in range(3))):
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


def thousands(n: int) -> int:
    return round(n / 1000)


def tables(out: Path) -> None:
    rs = records(out, "shares")
    group = {r.key: r.group for r in requests()}
    right = {r.key: r.right for r in requests()}
    at = {(r["key"], r["limit"], r["side"]): r for r in rs}
    keys = list(group)
    print(f"{len(keys)} requests, {len(LIMITS)} limits (0 is none), {len(rs)} runs")

    wrong = [k for k, r in at.items() if verdict(r) != "open" and right[k[0]] != "open" and verdict(r) != right[k[0]]]
    other = [(k, n) for k in keys for n in LIMITS if text(at[k, n, "command"]) != text(at[k, n, "equal"])]
    print(f"wrong replies: {wrong}\nthe private copy with the command's policy has another text: {other}")

    print("\nanswered, by limit")
    for g in dict.fromkeys(group.values()):
        ks = [k for k in keys if group[k] == g]
        print(f"  {g} ({len(ks)}; {sum(right[k] != 'open' for k in ks)} of them are decided by the search of one or all alternatives, the others at most by the table)")
        for n in LIMITS:
            print(f"    {n:7}: " + ", ".join(f"{s} {sum(verdict(at[k, n, s]) != 'open' for k in ks)}" for s in SIDES))
    for n in LIMITS:
        for word, a, b in (("gained", "equal", "remaining"), ("lost", "remaining", "equal")):
            some = [k for k in keys if verdict(at[k, n, a]) == "open" != verdict(at[k, n, b])]
            if some:
                print(f"  {word} by `remaining` at {n}: {some}")

    print("\none slow alternative, by its place: answered with the command's policy")
    for slow in ("yes", "no", "open"):
        for ways in (2, 4, 8):
            for p in places(ways):
                k = f"{slow}_{ways}_{p}"
                print(f"  {k:9}" + "".join(f" {need}: " + " ".join(f"{verdict(at[f'{k}({need})', n, 'equal']):4}" for n in LIMITS) for need in (4, 6)))

    print("\nwhat the parts spend, in thousands of heartbeats, with the command's policy")
    for n in LIMITS:
        runs = [at[k, n, "equal"] for k in keys]
        parts = [p for r in runs for p in r["parts"] if p["piece"].startswith("way")]
        over = [p["used"] - p["allowed"] for p in parts if p["allowed"] and p["used"] > p["allowed"]]
        total = [sum(p["used"] for p in r["parts"] if p["piece"] != "table") for r in runs]
        fast = n * 1000 // 4
        found = [p for p in parts if p["ended"].startswith("the fast way used up")]
        joint = [p for r in runs for p in r["parts"] if p["piece"] == "joint"]
        tabled = [p for r in runs for p in r["parts"] if p["piece"] == "table"]
        print(f"  limit {n}: {len(parts)} alternatives, median {statistics.median(p['used'] for p in parts) / 1000:.1f}, most {thousands(max(p['used'] for p in parts))}; over their part {len(over)}, by up to {thousands(max(over, default=0))}")
        print(f"    all alternatives and checks: most {thousands(max(total))} of {thousands(fast)}; over that {sum(bool(fast) and t > fast for t in total)}; alternatives cut off by their part {len(found)}")
        print(f"    joint checks: {len(joint)}, {dict(Counter(p['ended'][:40] for p in joint))}, at most {thousands(max((p['used'] for p in joint), default=0))}, and in the kernel {thousands(max((p['kernel'] for p in joint), default=0))} of {thousands(max((p['kernelAllowed'] for p in joint), default=0))}")
        print(f"    table: {len(tabled)}, left for it at least {thousands(min((p['allowed'] for p in tabled), default=0))}, {dict(Counter('a reply' if p['ended'] == 'a reply' else 'stopped' for p in tabled))}")

    def left(k: str, n: int) -> bool:
        """Whether an alternative was cut off by its equal part while the fast way had heartbeats left. What the copy with `remaining` allows the same alternative is what is left when it starts, after the reading and those before it."""
        open_to = {p["piece"]: p["allowed"] for p in at[k, n, "remaining"]["parts"]}
        cut = [p for p in at[k, n, "equal"]["parts"] if p["piece"].startswith("way") and p["ended"].startswith("the fast way used up")]
        return any(open_to.get(p["piece"], 0) > p["used"] for p in cut)

    waste = [(k, n) for k in keys for n in LIMITS if left(k, n)]
    print(f"\nan alternative cut off by its part while the fast way had heartbeats left: {len(waste)}: {waste}")

    times: dict[tuple[str, int, str], list[int]] = defaultdict(list)
    for repeat in range(3):
        for r in records(out, f"time-{repeat}"):
            times[r["key"], r["limit"], r["side"]].append(r["us"])
    ms = {k: statistics.median(v) / 1000 for k, v in times.items()}
    print("\nmedians of three, quiet")
    for n in (200_000, 50_000):
        ks = sorted({k for k, limit, _ in ms if limit == n})
        print(f"  limit {n}, {len(ks)} requests: " + ", ".join(f"{s} {sum(ms[k, n, s] for k in ks) / 1000:.1f} s" for s in SIDES))
        for k in ks:
            if abs(ms[k, n, "remaining"] - ms[k, n, "equal"]) > 100:
                print(f"    {k:14} {ms[k, n, 'equal']:6.0f} -> {ms[k, n, 'remaining']:6.0f} ms, {verdict(at[k, n, 'equal'])} -> {verdict(at[k, n, 'remaining'])}")


def main(args: list[str]) -> None:
    kinds = {"shares": shares, "pack": pack, "tables": tables}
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
