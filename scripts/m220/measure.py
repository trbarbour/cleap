#!/usr/bin/env python3
"""Step M220: up to two equal parts for the check of a found result. PROTOCOL.md has the rules.

    python3 scripts/m220/measure.py run KIND DIR    # constructed, held, more, near, six or ordinary
    python3 scripts/m220/measure.py time DIR        # one process, with nothing else running
    python3 scripts/m220/measure.py pack DIR
    python3 scripts/m220/measure.py tables DIR      # DIR or data. Ends with an error if a rule says stop

First `lake build` in scripts/m197. JOBS is the number of processes. A file that is finished isn't run again."""

from __future__ import annotations

import lzma
import statistics
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import held as Q  # noqa: E402

M212 = Q.load("m212_measure", HERE.parent / "m212" / "measure.py")
M197 = Q.M197
verdict, text, of = M197.verdict, M197.text, M197.of
NEAR = {"after_held0_8_0": (8_000, 9_000), "after_held3_8_0": (10_700, 12_000), "after_held3_8_7": (13_800, 15_200), "competing_held0_held5": (16_800, 18_500)}
"""The range of limits of each, every 100 thousand."""
RULES = ("left", "share", "spare")
NOISE: int = M212.NOISE
Record = dict[str, Any]
At = dict[tuple[str, int, str], Record]
Run = tuple[Any, tuple[int, ...]]
SETS: dict[str, tuple[list[Run], tuple[str, ...]]] = {
    "near": ([(r, tuple(range(NEAR[r.key][0], NEAR[r.key][1] + 1, 100))) for r in Q.constructed() if r.key in NEAR], RULES),
    "six": ([(r, M197.LIMITS) for r in Q.constructed() + Q.held()], ("command", *RULES)),
    "ordinary": ([(r, M197.LIMITS) for r in Q.ordinary()], RULES[1:]),
    "constructed": ([(r, M212.GRID) for r in Q.constructed()], RULES),
    "held": ([(r, M212.GRID) for r in Q.held()], RULES),
    "more": ([(r, M212.GRID[:22]) for r in Q.more()], RULES),
}
AT_ONCE = 7
"""The limits of one request in one file, so that a run can be stopped and taken up again."""


def run(out: Path, name: str) -> None:
    """Each request and a few limits in a file of its own. All of a query's requests in `ordinary` share one."""
    some, sides = SETS[name]
    jobs: list[tuple[str, list[Any], tuple[int, ...]]] = []
    if name == "ordinary":
        by: dict[str, list[Any]] = defaultdict(list)
        for r, _ in some:
            by[r.q].append(r)
        jobs = [(f"{name}-{i:03}", rs, M197.LIMITS) for i, rs in enumerate(by.values())]
    else:
        jobs = [(f"{name}-{r.q}-{i}", [r], limits[i : i + AT_ONCE]) for r, limits in some for i in range(0, len(limits), AT_ONCE)]
    with ThreadPoolExecutor(M197.JOBS) as pool:
        got = [x for part in pool.map(lambda j: M197.lean(out, *j, sides), jobs) for x in part]
    M197.write(out / f"{name}.jsonl", got)
    print(f"{name}: {len(got)} records", flush=True)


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


def compare(at: At, runs: list[tuple[str, int]], a: str, b: str) -> tuple[list[tuple[str, int]], list[tuple[str, int]]]:
    won = [(k, n) for k, n in runs if verdict(at[k, n, a]) == "open" != verdict(at[k, n, b])]
    lost = [(k, n) for k, n in runs if verdict(at[k, n, a]) != "open" == verdict(at[k, n, b])]
    return won, lost


def named(ts: list[tuple[str, int]]) -> str:
    by: dict[str, list[int]] = defaultdict(list)
    for k, n in ts:
        by[k].append(n)
    return "; ".join(f"{k} at {M212.spans(ns)}" for k, ns in by.items()) or "none"


def tables(out: Path) -> None:
    stop: list[str] = []
    for name, (some, sides) in SETS.items():
        at: At = M212.index(M197.records(out, name))
        runs = [(r.key, n) for r, limits in some for n in limits]
        right = {r.key: r.right for r, _ in some}
        assert len(at) == len(runs) * len(sides), name
        wrong = [t for t, r in at.items() if "open" not in (verdict(r), right[t[0]]) and verdict(r) != right[t[0]]]
        print(f"## {name}: {len(some)} requests, {len(runs)} pairs with a limit, {len(at)} runs\n\nwrong: {wrong or 'none'}")
        print("answers: " + ", ".join(f"{s} {sum(verdict(at[k, n, s]) != 'open' for k, n in runs)}" for s in sides if s != "command"))
        stop += ["wrong"] * bool(wrong)
        for a, b in [(a, b) for a, b in (("left", "share"), ("left", "spare"), ("share", "spare")) if a in sides]:
            won, lost = compare(at, runs, a, b)
            print(f"{a} -> {b}: won {len(won)}, lost {len(lost)}\n    lost: {named(lost)}")
            if a == "share":
                print(f"    won: {named(won)}")
        if "left" in sides:
            # The full matrix: who has an answer, in the order of `RULES`.
            count: dict[str, int] = defaultdict(int)
            for k, n in runs:
                count["".join("+" if verdict(at[k, n, s]) != "open" else "-" for s in RULES)] += 1
            print("left, share, spare: " + ", ".join(f"{c} {n}" for c, n in sorted(count.items())))
        if "command" in sides:
            other = [(k, n) for k, n in runs if text(at[k, n, "command"]) != text(at[k, n, "share"])]
            print(f"`share` has another text than the command: {named(other)}")
            stop += ["copies"] * bool(other)
        gone = [(k, n) for k, n in runs if checked(at[k, n, "share"]) and not checked(at[k, n, "spare"])]
        print(f"a check accepted with `share` and not with `spare`: {named(gone)}")
        stop += ["accepts_mono"] * bool(gone)
        pairs = [(M212.used(b) - M212.used(a), sum(M212.share(b, p) for p in of(b, "found")), k, n) for k, n in runs for a, b in [(at[k, n, "share"], at[k, n, "spare"])] if not checked(b)]
        # In `near` every check is accepted with `spare`, so there is none.
        most = max(pairs, key=lambda p: p[0] - p[1], default=(0, 0, "no run", 0))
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

    # There are six runs of `share`: every other one is its own control.
    share = {k: middle(got[k, "share"][0::2]) for k in keys}
    control = {k: middle(got[k, "share"][1::2]) for k in keys}
    spare = {k: middle(got[k, "spare"]) for k in keys}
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
            run(Path(d).resolve(), kind)
        case ["time" | "pack" | "tables" as kind, d]:
            {"time": timed, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
