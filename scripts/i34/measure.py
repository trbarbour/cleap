#!/usr/bin/env python3
"""Step I34: what the recorded runs of the queue say a waiting change costs. Real measurements only; the simulation is replay.py.

    scripts/i34/measure.py      Markdown, from cycles.json (the integrator's log) and landings.json (GitHub's and the records' times)

The log has no times for single changes. So the cost of each is fitted: seconds from a landing to the next choice = a + b x (ready changes
confirmed) + c x (ready changes whose generated lists were tested). The intervals are percentiles of 2,000 resamplings of the landings.
"""
from __future__ import annotations

import json
import random
import statistics
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any, Final

HERE: Final = Path(__file__).resolve().parent
QUIET: Final = "2026-12-24T17:12"        # before PR 504 landed, the log of pairs held some choices up
# Landings that something else disturbed (the integrator's notes): a planning change merged by hand meanwhile, or a job run again.
WAYS: Final = ("neither", "PR 530", "PRs 530 and 558")
DISTURBED: Final = frozenset({487, 497, 510, 529, 531, 542})
LONGEST: Final = 300.0                   # a longer pause wasn't a choice: the queue was empty, or a person was at work


@dataclass(frozen=True)
class Scan:
    pr: int
    seconds: float                       # from the landing before to the printed order
    open: int
    ready: int
    tested: int
    settled: bool                        # with PR 530's selection, which confirms only what the choice rests on
    once: bool                           # with PR 558's list of generated files, made once for each main
    at: str

    @property
    def confirmed(self) -> int:
        return 1 if self.settled else self.ready

    @property
    def lists(self) -> int:
        return min(1, self.tested) if self.once else self.tested

    @property
    def way(self) -> str:
        return "PRs 530 and 558" if self.once else "PR 530" if self.settled else "neither"


def ts(s: str) -> float:
    return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()


def fit(xs: Sequence[tuple[float, ...]], ys: Sequence[float]) -> tuple[float, ...] | None:
    """Least squares; None if the columns don't tell the unknowns apart."""
    n = len(xs[0])
    m = [[sum(x[i] * x[j] for x in xs) for j in range(n)] + [sum(x[i] * y for x, y in zip(xs, ys))] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(m[r][i]))
        if abs(m[p][i]) < 1e-9:
            return None
        m[i], m[p] = m[p], m[i]
        for r in range(n):
            if r != i:
                f = m[r][i] / m[i][i]
                m[r] = [u - f * v for u, v in zip(m[r], m[i])]
    return tuple(m[i][n] / m[i][i] for i in range(n))


@dataclass(frozen=True)
class Fit:
    n: int
    values: tuple[float, ...]
    ranges: tuple[tuple[float, float], ...]      # 95%
    spread: float                                # of what the fit leaves over

    def row(self, name: str) -> str:
        return f"| {name} | {self.n} | " + " | ".join(f"{v:.1f} ({a:.1f} to {b:.1f})" for v, (a, b) in zip(self.values, self.ranges)) + f" | {self.spread:.0f} |"


def resample(xs: Sequence[tuple[float, ...]], ys: Sequence[float], times: int = 2000) -> Fit:
    best = fit(xs, ys)
    assert best is not None and len(xs) > len(best)
    rng = random.Random(34)
    tries = []
    for _ in range(times):
        k = [rng.randrange(len(xs)) for _ in xs]
        if (b := fit([xs[i] for i in k], [ys[i] for i in k])) is not None:
            tries.append(b)
    ranges = []
    for i in range(len(best)):
        v = sorted(t[i] for t in tries)
        ranges.append((v[int(0.025 * len(v))], v[int(0.975 * len(v))]))
    return Fit(len(xs), best, tuple(ranges), statistics.pstdev([y - sum(b * u for b, u in zip(best, x)) for x, y in zip(xs, ys)]))


def scans(cycles: list[dict[str, object]]) -> list[Scan]:
    out = []
    for c in cycles:
        if c["after"] is None or c["pr"] is None:
            continue
        s = Scan(int(str(c["pr"])), ts(str(c["at"])) - ts(str(c["after"])), int(str(c["open"])), int(str(c["ready"])), int(str(c["tested"])), bool(c["lazy"]), bool(c["once"]), str(c["at"]))
        if s.seconds <= LONGEST:
            out.append(s)
    return out


def model(rows: list[Scan]) -> Fit:
    return resample([(1.0, float(s.confirmed), float(s.lists)) for s in rows], [s.seconds for s in rows])


def routes(cycles: list[dict[str, Any]], changes: dict[int, Any]) -> dict[str, list[float]]:
    """How long the checks took, by what they could start from. A landing that needs Agda only publishes no store of compiled Lean modules, so
    the Lean suite after it found an old one, until PR 541. A landing of documents alone runs the Lean suite."""
    repaired = next(ts(str(c["landed"])) for c in cycles if c["pr"] == 541)
    names = ("Agda only", "Lean, after a landing that ran the Lean suite", "Lean, after one that ran Agda only, before PR 541", "The same, with PR 541")
    out: dict[str, list[float]] = {n: [] for n in names}
    for c in cycles:
        if c["landed"] is None or c["pr"] in DISTURBED:
            continue
        checks = changes[c["pr"]]["checks"]
        k = 0 if "lean" not in c["kind"] else 1 if c["before"] != "agda" else 3 if ts(c["at"]) > repaired else 2
        out[names[k]].append(ts(checks["green"]) - ts(checks["first"]))
    return out


def main() -> int:
    cycles = json.loads((HERE / "cycles.json").read_text())
    changes = {c["pr"]: c for c in json.loads((HERE / "landings.json").read_text())["changes"]}
    rows = scans(cycles)
    late = [s for s in rows if s.at > QUIET]
    print(f"{len(cycles)} choices in the log; {len(rows)} come right after a landing, {len(late)} of them after 17:12 UTC.\n")
    print("| Fitted to | Choices | Fixed, s | Each ready change confirmed, s | Each change whose lists are tested, s | Left over, s |\n|---|---:|---:|---:|---:|---:|")
    print(model(late).row("**After 17:12, every way**"))
    print(model([s for s in late if not s.settled]).row("After 17:12, with neither PR"))
    print(model(rows).row("The whole day"))
    print("\n| Open changes | Choices | The queue ran with | Seconds from landing to choice: median, range |\n|---|---:|---|---:|")
    for lo, hi in ((1, 12), (13, 24), (25, 32), (33, 45)):
        for way in WAYS:
            v = [s.seconds for s in late if lo <= s.open <= hi and s.way == way]
            if v:
                print(f"| {lo} to {hi} | {len(v)} | {way} | {statistics.median(v):.0f}, {min(v):.0f} to {max(v):.0f} |")
    # The way from one landing to the next.
    at: dict[int, float] = {pr: ts(c["merged"]) for pr, c in changes.items() if c["merged"]}
    whole, parts, lags, ways = [], [], [], []
    for c in cycles:
        if c["after"] is None or c["landed"] is None or c["pr"] in DISTURBED or ts(c["at"]) - ts(c["after"]) > LONGEST:
            continue
        assert abs(at[c["pr"]] - ts(c["landed"])) < 90, (c["pr"], "the log and GitHub disagree on a landing")
        total = ts(c["landed"]) - ts(c["after"])
        choose = ts(c["at"]) - ts(c["after"])
        checks = changes[c["pr"]]["checks"]
        if checks["green"] and ts(checks["first"]) > ts(c["at"]):
            whole.append((total, float(c["open"])))
            parts.append((choose, ts(checks["first"]) - ts(c["at"]), ts(checks["green"]) - ts(checks["first"]), ts(c["landed"]) - ts(checks["green"])))
            lags.append((parts[-1][3], float(c["open"])))
            ways.append("PRs 530 and 558" if c["once"] else "PR 530" if c["lazy"] else "neither")
    print(f"\n{len(whole)} undisturbed landings right after another one, seconds (median, range):\n\n| Until | | |\n|---|---:|---:|")
    for name, k in (("the choice", 0), ("its checks begin", 1), ("they are green", 2), ("it has landed", 3)):
        v = [p[k] for p in parts]
        print(f"| {name} | {statistics.median(v):.0f} | {min(v):.0f} to {max(v):.0f} |")
    t = [w for w, _ in whole]
    print(f"| **in all** | **{statistics.median(t):.0f}** | {min(t):.0f} to {max(t):.0f} |")
    print("\n| The queue ran with | Such landings | Until the choice: median, range | In all: median, range |\n|---|---:|---:|---:|")
    for way in WAYS:
        v, a = [p[0] for p, x in zip(parts, ways) if x == way], [w for (w, _), x in zip(whole, ways) if x == way]
        print(f"| {way} | {len(v)} | {statistics.median(v):.0f}, {min(v):.0f} to {max(v):.0f} | {statistics.median(a):.0f}, {min(a):.0f} to {max(a):.0f} |")
    now = [x for x in late if x.once]
    left = resample([(1.0, float(x.open)) for x in now], [x.seconds for x in now])
    print(f"\nWith PRs 530 and 558, for each open change: {left.values[1]:.1f} s more until the choice ({left.ranges[1][0]:.1f} to {left.ranges[1][1]:.1f}; {len(now)} choices).")
    print("\n| The checks of a landing | Landings | Seconds from the first to the last: median, range |\n|---|---:|---:|")
    for name, v in routes(cycles, changes).items():
        print(f"| {name} | {len(v)} | {statistics.median(v):.0f}, {min(v):.0f} to {max(v):.0f} |")
    lag = resample([(1.0, o) for _, o in lags], [l for l, _ in lags])
    print(f"\nFrom green to landed, for each open change: {lag.values[1]:.2f} s ({lag.ranges[1][0]:.2f} to {lag.ranges[1][1]:.2f}).")
    base, f = statistics.median(t), model(late)
    print(f"\nLandings in a busy hour at the median interval of {base:.0f} s: {3600 / base:.2f}. With ten more waiting changes, all ready:\n\n| | s more for each landing | Landings in an hour |\n|---|---:|---:|")
    for name, b, share in (("every one confirmed, none in the lists", 1, 0.0), ("every one confirmed, one in four in the lists", 1, 0.25), ("only what the choice rests on, one in four in the lists", 0, 0.25)):
        vals = [10 * (b * x + share * y) for x, y in ((f.values[1], f.values[2]), (f.ranges[1][0], f.ranges[2][0]), (f.ranges[1][1], f.ranges[2][1]))]
        print(f"| {name} | {vals[0]:.0f} ({vals[1]:.0f} to {vals[2]:.0f}) | {3600 / (base + vals[0]):.2f} |")
    return 0


if __name__ == "__main__":
    sys.exit(main())
