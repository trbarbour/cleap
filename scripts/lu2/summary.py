#!/usr/bin/env python3
"""Step LU2: the tables of doc/reports/REPORT-LU2.md, from the files that measure.py wrote.

    python3 scripts/lu2/summary.py DIR > scripts/lu2/summary.txt

It stops at a wrong answer, and at an answer that differs from the one of `today`."""

from __future__ import annotations

import json
import re
import statistics
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lu1"))
import weeks as lu1  # noqa: E402

ORDERS = ("today", "first", "capped")


@dataclass(frozen=True)
class Reply:
    key: str
    order: str
    by: str | None
    ms: float
    stages: tuple[int, ...]
    text: str
    error: bool

    @property
    def verdict(self) -> str:
        if self.error:
            return "limit" if re.search("heartbeats|recursion depth", self.text) else "error"
        for start, v in (("has a result", "yes"), ("certified", "no"), ("excluded", "no"), ("unanswered", "open"), ("unattainable", "open")):
            if self.text.startswith(start):
                return v
        raise AssertionError(self.text)

    @property
    def point(self) -> str:
        """The result with its private numbers, without the words on where they are from."""
        return self.text.split(" (")[0]


def load(path: Path) -> list[Reply]:
    out: list[Reply] = []
    for x in path.read_text().splitlines():
        r = json.loads(x)
        [m] = r["said"]
        out.append(Reply(r["key"], r["order"], r["by"], r["us"] / 1000, tuple(r["stages"]), m["text"], m["error"]))
    return out


def spread(xs: list[float]) -> str:
    s = sorted(xs)
    return f"median {statistics.median(s):6.0f}  95% {s[int(0.95 * (len(s) - 1))]:6.0f}  most {s[-1]:6.0f}  sum {sum(s) / 1000:6.1f} s"


def table(replies: dict[str, dict[str, list[Reply]]]) -> None:
    for o in ORDERS:
        first = [r[o][0] for r in replies.values()]
        said = Counter(r.verdict for r in first)
        ms = [statistics.median(x.ms for x in r[o]) for r in replies.values()]
        print(f"  {o:7s}{said['yes']:4d} yes{said['no']:4d} no{said['open']:4d} open{said['limit']:4d} at a limit; {sum(r.by == 'finder' for r in first):4d} by the finder; ms: {spread(ms)}")


def group(rows: list[Reply]) -> dict[str, dict[str, list[Reply]]]:
    out: dict[str, dict[str, list[Reply]]] = defaultdict(lambda: defaultdict(list))
    for r in rows:
        out[r.key][r.order].append(r)
    return out


def agree(replies: dict[str, dict[str, list[Reply]]]) -> None:
    for key, r in replies.items():
        for o in ORDERS:
            assert len({(x.verdict, x.text) for x in r[o]}) == 1, f"{key}: {o} says different things"
            if r["today"][0].verdict in ("yes", "no"):
                assert r[o][0].verdict == r["today"][0].verdict, f"{key}: {o} against today"


def weeks(out: Path, scale: int) -> None:
    replies = group(load(out / f"weeks-{scale}.jsonl"))
    truth = {w.name: lu1.possible(w) for w in lu1.weeks()}
    agree(replies)
    for key, r in replies.items():
        for o in ORDERS:
            assert r[o][0].verdict in ("limit", "yes" if truth[key] else "no"), f"{key}: {o} is wrong"
    print(f"\nThe {len(replies)} weeks, hours times {scale}")
    table(replies)


def queries(out: Path) -> None:
    replies = group([r for i in range(3) for r in load(out / f"queries-{i}.jsonl")])
    left = [k for k, r in replies.items() if r["today"][0].verdict == "error"]
    for k in left:
        del replies[k]
    agree(replies)
    print(f"\nThe {len(replies)} requests of checked-in files; {len(left)} others aren't closed terms")
    table(replies)
    for o in ORDERS[1:]:
        found = {k: r for k, r in replies.items() if r[o][0].by == "finder"}
        kinds: Counter[str] = Counter()
        for r in found.values():
            t, x = r["today"][0], r[o][0]
            if t.verdict != "yes" or x.verdict != "yes":
                kinds[f"{t.verdict} -> {x.verdict}"] += 1
            elif t.point.split(",")[0] != x.point.split(",")[0]:
                kinds["another value"] += 1
            elif t.point != x.point:
                kinds["the same value, other private numbers or none"] += 1
            else:
                kinds["the same value and numbers"] += 1
        print(f"\n{o}: the finder's replies against today's: " + "; ".join(f"{n} {k}" for k, n in kinds.most_common()))
        lines = [(len(r["today"][0].text.splitlines()), len(r[o][0].text.splitlines())) for r in found.values() if r["today"][0].verdict == "no"]
        if lines:
            old, new = [a for a, _ in lines], [b for _, b in lines]
            print(f"  lines of a 'no': today median {statistics.median(old)}, most {max(old)}; finder median {statistics.median(new)}, most {max(new)}")
        missed = [r[o][0] for r in replies.values() if r[o][0].by == "today"]
        print(f"  not by the finder: {len(missed)}, of which it was asked and had no answer: {sum(r.stages[1] > 0 for r in missed)}")
        change = sorted((statistics.median(x.ms for x in r[o]) - statistics.median(x.ms for x in r["today"]), k) for k, r in replies.items())
        print(f"  faster by more than 100 ms: {sum(d < -100 for d, _ in change)}; slower by more than 100 ms: {sum(d > 100 for d, _ in change)}")
        for d, k in change[::-1]:
            if d > 100:
                r = replies[k]
                print(f"    +{d:.0f} ms on {statistics.median(x.ms for x in r['today']):.0f} ms, by {r[o][0].by}: {k}")
        asked = [r[o][0].stages for r in replies.values()]
        for i, name in enumerate(("eligible", "rows", "search", "kernel")):
            xs = [s[i] / 1000 for s, r in zip(asked, replies.values()) if i == 0 or r[o][0].by == "finder"]
            print(f"  {name:8s} ms: {spread(xs)}")


def main() -> None:
    out = Path(sys.argv[1])
    for scale in (1, 4, 60):
        weeks(out, scale)
    print("\nA plan checked, and another plan asked for")
    plans = group(load(out / "plans.jsonl"))
    agree(plans)
    for key, r in plans.items():
        print(f"  {key}: " + ", ".join(f"{o} {r[o][0].verdict} {r[o][0].ms:.0f} ms by {r[o][0].by}" for o in ORDERS))
    queries(out)


if __name__ == "__main__":
    main()
