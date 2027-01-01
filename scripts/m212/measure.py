#!/usr/bin/env python3
"""Step M212: a failed check and the table after it. PROTOCOL.md has the rules.

    python3 scripts/m212/measure.py six DIR       # step M197's six limits, three sides
    python3 scripts/m212/measure.py grid DIR      # the grid, and the command where the rules differ
    python3 scripts/m212/measure.py time DIR      # one process, with nothing else running; after `grid`
    python3 scripts/m212/measure.py pack DIR
    python3 scripts/m212/measure.py tables DIR    # DIR or data. Ends with an error if a rule says stop

First `lake build` in scripts/m197. JOBS is the number of processes. A file that is finished isn't run again."""

from __future__ import annotations

import lzma
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import falls as Q  # noqa: E402

M197 = Q.M197
text, verdict, of, over = M197.text, M197.verdict, M197.of, M197.over
SIX: tuple[int, ...] = M197.LIMITS
GRID = tuple(10 * round(600 * 1.05**i) for i in range(39))
RULES = ("left", "share")
NAMES = ("six", "grid", "asked", "time")
NOISE = 40_000
"""Heartbeats: what two runs of the same request differ by, and what stands between the parts."""
Record = dict[str, Any]
At = dict[tuple[str, int, str], Record]


def six(out: Path) -> None:
    M197.every(out, "six", Q.requests(), SIX, ("command", *RULES))


def grid(out: Path) -> None:
    got = M197.every(out, "grid", Q.requests(), GRID, RULES)
    at = index(got)
    asked = []
    for r in Q.requests():
        limits = tuple(n for n in GRID if verdict(at[r.key, n, "left"]) != verdict(at[r.key, n, "share"]))
        if limits:
            asked += M197.lean(out, f"asked-{r.q}", [r], limits, ("command",))
    M197.write(out / "asked.jsonl", asked)


def index(rs: list[Record]) -> At:
    return {(r["key"], r["limit"], r["side"]): r for r in rs}


def timed(out: Path) -> None:
    some = Q.requests()
    both = [r for r in some if r.group == "after" and r.key.endswith("8_0")]
    M197.lean(out, "warm", some[:1], (20_000,), RULES)
    sides = ("left", "share", "share", "left", "left", "share")
    M197.write(out / "time.jsonl", M197.lean(out, "time-20", some, (20_000,), sides) + M197.lean(out, "time-12", both, (12_500,), sides))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Reading


def failed(r: Record) -> int:
    """The found results whose check failed."""
    return sum(1 for p in of(r, "found") if p["ended"] != "accepted")


def fell(r: Record) -> bool:
    """The table answered after a failed check."""
    return failed(r) > 0 and verdict(r) != "open" and bool(of(r, "table"))


def fast(r: Record) -> list[Record]:
    return [p for p in r["parts"] if p["piece"] != "table"]


def used(r: Record) -> int:
    return sum(int(p["used"]) for p in fast(r))


def share(r: Record, p: Record) -> int:
    return int(r["limit"]) * 1000 // 4 // int(p["all"]) if p["all"] else 0


def bound(r: Record) -> int:
    """`M186Policy.total_within`."""
    ps = fast(r)
    return int(int(r["limit"]) * 250 + sum(share(r, p) for p in ps[1:]) + sum(max(0, over(p)) for p in ps))


def spans(limits: list[int]) -> str:
    return ", ".join(f"{n:,}" for n in limits)


def tables(out: Path) -> None:
    some = Q.requests()
    group = {r.key: Q.group(r) for r in some}
    s, g, asked = (index(M197.records(out, name)) for name in NAMES[:3])
    assert len(s) == len(some) * len(SIX) * 3 and len(g) == len(some) * len(GRID) * 2
    stop: list[str] = []

    wrong = [t for t, r in (s | g | asked).items() if verdict(r) == "no"]
    copies = [(k, n) for k, n, side in s if side == "share" and text(s[k, n, "share"]) != text(s[k, n, "command"])] + [t for t, r in asked.items() if text(r) != text(g[t[0], t[1], "share"])]
    print(f"{len(some)} requests, {len(s) + len(g) + len(asked)} runs; wrong: {wrong or 'none'}; `share` has another text than the command: {copies or 'none'}")
    stop += ["wrong"] * bool(wrong) + ["copies"] * bool(copies)

    for title, at, limits in (("Step M197's six limits", s, SIX), (f"The grid, {len(GRID)} limits", g, GRID)):
        print(f"\n## {title}\n\nlimit: answers with the old rule -> now; won, lost; answers of the table after a failed check, before -> now; the most that one request was over by, million")
        won_all = lost_all = 0
        for n in limits:
            rows = [(k, at[k, n, "left"], at[k, n, "share"]) for k in group]
            won = [k for k, a, b in rows if verdict(a) == "open" != verdict(b)]
            lost = [k for k, a, b in rows if verdict(a) != "open" == verdict(b)]
            won_all += len(won)
            lost_all += len(lost)
            most = max(sum(max(0, over(p)) for p in fast(b)) for _, _, b in rows) / 1e6
            print(f"  {n:,}: {sum(verdict(a) != 'open' for _, a, _ in rows)} -> {sum(verdict(b) != 'open' for _, _, b in rows)}; won {len(won)}, lost {len(lost)}{' (' + ', '.join(lost) + ')' if lost else ''}; {sum(fell(a) for _, a, _ in rows)} -> {sum(fell(b) for _, _, b in rows)}; {most:.1f}")
        print(f"  all: won {won_all}, lost {lost_all}, of {len(limits) * len(group)}")
        if title.startswith("Step") and lost_all:
            stop.append("lost at one of the six")

    print("\n## Each request on the grid\n\nfirst limit with an answer, before -> now; won at; lost at; the table after a failed check, now, at")
    for k in group:
        rows = [(n, g[k, n, "left"], g[k, n, "share"]) for n in GRID]
        first = [next((f"{n:,}" for n, *x in rows if verdict(x[i]) != "open"), "-") for i in (0, 1)]
        won = [n for n, a, b in rows if verdict(a) == "open" != verdict(b)]
        lost = [n for n, a, b in rows if verdict(a) != "open" == verdict(b)]
        fall = [n for n, _, b in rows if fell(b)]
        print(f"  {group[k]:9} {k}: {first[0]} -> {first[1]}; won {len(won)}; lost {spans(lost) or 'none'}; {f'{fall[0]:,} to {fall[-1]:,}' if fall else 'none'}")

    print("\n## The theorems\n")
    runs = [(s, k, n) for k in group for n in SIX] + [(g, k, n) for k in group for n in GRID]
    extra = [(used(at[k, n, "share"]) - used(at[k, n, "left"]) - sum(share(at[k, n, "share"], p) for p in of(at[k, n, "share"], "found")), k, n) for at, k, n in runs]
    print(f"  more than `left` and an equal part for each found result, thousand heartbeats, at most: {max(extra)[0] / 1000:.0f}")
    cost = [((used(b) - used(a)) / (n * 1000), k, n) for at, k, n in runs for a, b in [(at[k, n, "left"], at[k, n, "share"])] if failed(b) and of(b, "table")]
    print(f"  what a failed check cost the table, part of the whole limit: at most {max(cost)[0]:.1%} ({max(cost)[1]} at {max(cost)[2]:,}), in the middle {statistics.median(c for c, *_ in cost):.1%}, {len(cost)} runs")
    gap = max((used(r) / bound(r), r["key"], r["limit"], r["side"]) for r in (s | g).values() if r["parts"] and fast(r))
    print(f"  most of the bound `total_within` that a run used: {gap[0]:.0%} ({gap[1]} at {gap[2]:,}, {gap[3]})")
    if max(extra)[0] > NOISE:
        stop.append("ran_share")
    # A lost answer needs a table that had less than the check's equal parts to spare.
    for at, k, n in runs:
        a, b = at[k, n, "left"], at[k, n, "share"]
        if verdict(a) != "open" == verdict(b):
            parts = sum(share(b, p) for p in of(b, "found"))
            assert used(b) - used(a) <= parts + NOISE, (k, n)

    if any(out.glob("time.*")):
        times(out)
    if stop:
        sys.exit(f"STOP: {', '.join(stop)}")


def times(out: Path) -> None:
    got: dict[tuple[str, int, str], list[int]] = defaultdict(list)
    ends: dict[tuple[str, int, str], str] = {}
    for r in M197.records(out, "time"):
        t = (r["key"], r["limit"], r["side"])
        got[t].append(r["us"])
        ends[t] = "the table after a failed check" if fell(r) else "a check accepted" if verdict(r) != "open" and not of(r, "table") else "the table" if verdict(r) != "open" else "open"
    assert {len(x) for x in got.values()} == {3}
    ms = {t: statistics.median(xs) / 1000 for t, xs in got.items()}
    print("\n## Times, medians of three, quiet\n")
    for n in (20_000, 12_500):
        ks = [k for k, m, side in ms if m == n and side == "left"]
        print(f"{n:,}, {len(ks)} requests: before {sum(ms[k, n, 'left'] for k in ks) / 1000:.1f} s, now {sum(ms[k, n, 'share'] for k in ks) / 1000:.1f} s")
        kinds = defaultdict(list)
        for k in ks:
            kinds[ends[k, n, "left"], ends[k, n, "share"]].append(k)
        for (a, b), some in kinds.items():
            print(f"  {a} -> {b}: {len(some)}, {sum(ms[k, n, 'left'] for k in some) / 1000:.1f} -> {sum(ms[k, n, 'share'] for k in some) / 1000:.1f} s")
        slower = sorted(((ms[k, n, "share"] - ms[k, n, "left"], k) for k in ks), reverse=True)
        print("  more than 100 ms slower: " + (", ".join(f"{k} {ms[k, n, 'left']:.0f} -> {ms[k, n, 'share']:.0f}" for d, k in slower if d > 100) or "none") + f"; the most {slower[0][0]:.0f} ms, {slower[0][1]}")


def main(args: list[str]) -> None:
    match args:
        case ["six" | "grid" | "time" | "pack" | "tables" as kind, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            {"six": six, "grid": grid, "time": timed, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
