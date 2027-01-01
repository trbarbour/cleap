#!/usr/bin/env python3
"""Step M220: up to two equal parts for the check of a found result. PROTOCOL.md has the rules.

    python3 scripts/m220/measure.py run KIND DIR    # constructed, held, near, six or ordinary
    python3 scripts/m220/measure.py time DIR        # one process, with nothing else running
    python3 scripts/m220/measure.py pack DIR
    python3 scripts/m220/measure.py tables DIR      # DIR or data. Ends with an error if a rule says stop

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
import held as Q  # noqa: E402

M212 = Q.load("m212_measure", HERE.parent / "m212" / "measure.py")
M197 = Q.M197
verdict, text, of = M197.verdict, M197.text, M197.of
NEAR = ("after_held0_8_0", "after_held3_8_0", "after_held3_8_7", "competing_held0_held5")
RULES = ("left", "share", "spare")
NOISE: int = M212.NOISE
Record = dict[str, Any]
At = dict[tuple[str, int, str], Record]
SETS: dict[str, tuple[list[Any], tuple[int, ...], tuple[str, ...]]] = {
    "constructed": (Q.constructed(), M212.GRID, RULES),
    "held": (Q.held(), M212.GRID, RULES),
    "near": ([r for r in Q.constructed() if r.key in NEAR], tuple(range(8_000, 18_501, 100)), RULES),
    "six": (Q.constructed() + Q.held(), M197.LIMITS, ("command", *RULES)),
    "ordinary": (Q.ordinary(), M197.LIMITS, RULES[1:]),
}


def timed(out: Path) -> None:
    some = Q.constructed() + Q.held()
    M197.lean(out, "warm", some[:1], (20_000,), RULES)
    M197.write(out / "time.jsonl", M197.lean(out, "time-20", some, (20_000,), ("share", "spare", "share", "spare", "share", "share", "share", "share", "spare")))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in (*SETS, "time"):
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Reading


def checked(r: Record) -> bool:
    return any(p["ended"] == "accepted" for p in of(r, "found"))


def compare(at: At, keys: list[str], limits: tuple[int, ...], a: str, b: str) -> tuple[list[tuple[str, int]], list[tuple[str, int]]]:
    won = [(k, n) for k in keys for n in limits if verdict(at[k, n, a]) == "open" != verdict(at[k, n, b])]
    lost = [(k, n) for k in keys for n in limits if verdict(at[k, n, a]) != "open" == verdict(at[k, n, b])]
    return won, lost


def named(ts: list[tuple[str, int]]) -> str:
    by: dict[str, list[int]] = defaultdict(list)
    for k, n in ts:
        by[k].append(n)
    return "; ".join(f"{k} at {M212.spans(ns)}" for k, ns in by.items()) or "none"


def tables(out: Path) -> None:
    stop: list[str] = []
    for name, (some, limits, sides) in SETS.items():
        at: At = M212.index(M197.records(out, name))
        keys = [r.key for r in some]
        right = {r.key: r.right for r in some}
        assert len(at) == len(keys) * len(limits) * len(sides), name
        wrong = [t for t, r in at.items() if "open" not in (verdict(r), right[t[0]]) and verdict(r) != right[t[0]]]
        print(f"## {name}: {len(keys)} requests, {len(limits)} limits, {len(at)} runs\n\nwrong: {wrong or 'none'}")
        print("answers: " + ", ".join(f"{s} {sum(verdict(at[k, n, s]) != 'open' for k in keys for n in limits)}" for s in sides if s != "command"))
        stop += ["wrong"] * bool(wrong)
        for a, b in [(a, b) for a, b in (("left", "share"), ("left", "spare"), ("share", "spare")) if a in sides]:
            won, lost = compare(at, keys, limits, a, b)
            print(f"{a} -> {b}: won {len(won)}, lost {len(lost)}\n    lost: {named(lost)}")
            if a == "share":
                print(f"    won: {named(won)}")
        if "left" in sides:
            # The full matrix: who has an answer, in the order of `RULES`.
            count: dict[str, int] = defaultdict(int)
            for k in keys:
                for n in limits:
                    count["".join("+" if verdict(at[k, n, s]) != "open" else "-" for s in RULES)] += 1
            print("left, share, spare: " + ", ".join(f"{c} {n}" for c, n in sorted(count.items())))
        if "command" in sides:
            other = [(k, n) for k in keys for n in limits if text(at[k, n, "command"]) != text(at[k, n, "share"])]
            print(f"`share` has another text than the command: {named(other)}")
            stop += ["copies"] * bool(other)
        gone = [(k, n) for k in keys for n in limits if checked(at[k, n, "share"]) and not checked(at[k, n, "spare"])]
        print(f"a check accepted with `share` and not with `spare`: {named(gone)}")
        stop += ["accepts_mono"] * bool(gone)
        pairs = [(M212.used(b) - M212.used(a), sum(M212.share(b, p) for p in of(b, "found")), k, n) for k in keys for n in limits for a, b in [(at[k, n, "share"], at[k, n, "spare"])] if not checked(b)]
        most = max(pairs, key=lambda p: p[0] - p[1])
        print(f"more than `share` and an equal part for each found result, thousand heartbeats, at most: {(most[0] - most[1]) / 1000:.0f} ({most[2]} at {most[3]:,})")
        stop += ["ran_spare"] * (most[0] - most[1] > NOISE)
        cost = [(d / (n * 1000), k, n) for d, e, k, n in pairs if e and d > NOISE]
        if cost:
            print(f"a check that is stopped all the same cost the table more than now in {len(cost)} runs, part of the whole limit: middle {statistics.median(c for c, *_ in cost):.1%}, at most {max(cost)[0]:.1%} ({max(cost)[1]} at {max(cost)[2]:,})")
        print()
    if any(out.glob("time.*")):
        times(out)
    if stop:
        sys.exit(f"STOP: {', '.join(stop)}")


def times(out: Path) -> None:
    got: dict[tuple[str, str], list[Record]] = defaultdict(list)
    for r in M197.records(out, "time"):
        got[r["key"], r["side"]].append(r)
    keys = [r.key for r in Q.constructed() + Q.held()]

    def middle(rs: list[Record]) -> float:
        return float(statistics.median(r["us"] for r in rs)) / 1000

    # Of each three of `SIDES`, two are `share`: the first of them is the side and the second its own control.
    share, control, spare = ({k: middle(rs) for k in keys for rs in [pick(got, k)]} for pick in (lambda g, k: g[k, "share"][0::2], lambda g, k: g[k, "share"][1::2], lambda g, k: g[k, "spare"]))
    print(f"## Times at 20,000, medians of three, {len(keys)} requests\n\nshare {sum(share.values()) / 1000:.1f} s, share again {sum(control.values()) / 1000:.1f} s, spare {sum(spare.values()) / 1000:.1f} s")
    for title, other in (("share again", control), ("spare", spare)):
        d = sorted(((other[k] - share[k], k) for k in keys), reverse=True)
        print(f"{title}: more than 100 ms slower: " + (", ".join(f"{k} {share[k]:.0f} -> {other[k]:.0f}" for x, k in d if x > 100) or "none") + f"; the most {d[0][0]:.0f} ms, {d[0][1]}; more than 100 ms faster: " + (", ".join(f"{k} {share[k]:.0f} -> {other[k]:.0f}" for x, k in reversed(d) if x < -100) or "none"))
    first = [(k, got[k, "share"][0]["us"] / 1000, got[k, "spare"][0]["us"] / 1000) for k in keys]
    print("first runs, more than 100 ms slower: " + (", ".join(f"{k} {a:.0f} -> {b:.0f}" for k, a, b in first if b - a > 100) or "none"))


def main(args: list[str]) -> None:
    match args:
        case ["run", kind, d] if kind in SETS:
            Path(d).mkdir(parents=True, exist_ok=True)
            M197.every(Path(d).resolve(), kind, *SETS[kind])
        case ["time" | "pack" | "tables" as kind, d]:
            {"time": timed, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
