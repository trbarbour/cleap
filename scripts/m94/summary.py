#!/usr/bin/env python3
"""Step M94: checks the runs of `m94` without Lean and compares the ways.

    summary.py DIR

Whether there is an order is worked out again by a search with step M78's Python model, on the cleaned rows, which have to be the same as Lean's."""
import sys
from collections import Counter
from functools import cache
from pathlib import Path
from statistics import median
from typing import Any, NamedTuple

import trial

m78: Any = trial.m78
SETS = ("known", "fresh", "unit", "sparse", "difference")
WAYS = ("scratch", "push", "idle", "none", "lookup", "same", "greedy", "links")
Kept = tuple[tuple[tuple[int, ...], int], ...]


class Run(NamedTuple):
    nanos: float
    steps: list[str]


@cache
def ordered(kept: Kept, limit: int) -> bool:
    """Whether some order takes out all unknowns but the first. The places of the hidden ones are 1 and up."""
    rows = [(list(cs), k) for cs, k in kept]
    n = len(rows[0][0]) if rows else 1
    for i in range(1, n):
        left = trial.made(i, rows)
        if left is not None and len(left) <= limit and ordered(tuple((tuple(cs), k) for cs, k in trial.clean(left)), limit):
            return True
    return n == 1


def plain(step: str) -> str:
    return step.lstrip("*")


def kind(step: str) -> str:
    return plain(step).split(" ")[0]


def impossible(kept: list[Any]) -> bool:
    return bool(m78.impossible(kept))


def show(where: Path, name: str, which: str, limit: int) -> dict[str, float]:
    streams = [text.rstrip("\n").split("\t") for text in (where / f"{name}.{which}").open()]
    lines = [text.rstrip("\n").split("\t") for text in (where / f"{name}.{which}.{limit}").open()]
    size = len(WAYS) + 1
    assert len(lines) == size * len(streams)
    steps: Counter[str] = Counter()
    per: Counter[tuple[str, str]] = Counter()
    ms: dict[str, float] = dict.fromkeys(WAYS, 0.0)
    slower: Counter[str] = Counter()
    loss: dict[str, float] = dict.fromkeys(WAYS, 0.0)
    for i, (key, n, start, text, classes) in enumerate(streams):
        runs: dict[str, Run] = {}
        for line in lines[size * i:size * i + size]:
            assert line[0] == key
            runs[line[1]] = Run(median(map(int, line[2].split(","))) if line[2] else 0, line[3].split("|"))
        rows = trial_rows(text)
        first = int(start)
        kept = trial.clean(rows[:first][::-1])
        old: str | None = None
        for at, name_ in enumerate(["start", *classes.split(",")]):
            if at:
                kept = trial.clean([rows[first + at - 1], *rows[:first + at - 1][::-1]])
            shown = [(list(map(int, cs.split(","))), int(k)) for cs, k in (row.split(":") for row in runs["rows"].steps[at].split(";") if row)]
            assert shown == kept, key
            replies = {way: runs[way].steps[at] for way in WAYS}
            full = plain(replies["push"])
            assert replies["scratch"] == replies["push"], key
            assert plain(replies["idle"]) == full and kind(replies["lookup"]) == kind(full), key
            exists = not kept or ordered(tuple((tuple(cs), k) for cs, k in kept), limit)
            assert kind(full) == ("order" if exists else "dead"), key
            if at:
                per[name_, "steps"] += 1
                idle = replies["idle"].startswith("*")
                per[name_, "idle"] += idle
                assert idle or name_ != "repeat" and (name_ != "weaker" or impossible(kept)), key
                per[name_, "found"] += replies["lookup"].startswith("*")
                assert old is not None
                if old == "dead":
                    per[name_, "failures"] += 1
                    per[name_, "failures idle"] += idle
                    per[name_, "repaired"] += exists
                    assert not (idle and exists)
            steps["all"] += 1
            steps["order"] += exists
            for way in ("push", "idle", "none", "lookup", "same"):
                steps[f"searches {way}"] += not replies[way].startswith("*")
            steps["can't hold"] += impossible(kept)
            assert (kind(replies["none"]) == "none") >= impossible(kept), key
            if kind(replies["none"]) != "none":
                assert plain(replies["none"]) == full
            steps["same finds"] += kind(replies["same"]) == "order"
            assert exists or kind(replies["same"]) != "order" or limit == 6, key
            steps["same only"] += kind(replies["same"]) == "order" and not exists
            steps["greedy fails"] += kind(replies["greedy"]) == "dead"
            steps["greedy wrong"] += kind(replies["greedy"]) == "dead" and exists
            steps["links stop"] += kind(replies["links"]) == "links"
            steps["links wrong"] += kind(replies["links"]) == "links" and exists
            steps["wide"] += kind(full) == "dead" and not full.endswith(" 0")
            old = kind(full)
        for way in WAYS:
            ms[way] += runs[way].nanos / 1e6
            if runs[way].nanos > runs["push"].nanos:
                slower[way] += 1
                loss[way] += (runs[way].nanos - runs["push"].nanos) / 1e6
    print(f"\n== {name}, {which}, limit {limit}: {len(streams)} streams, {steps['all']} moments, an order in {steps['order']}, the rows can't hold in {steps['can' + chr(39) + 't hold']}, "
          f"failures with too many rows {steps['wide']}")
    for c in dict.fromkeys(c for c, _ in per):
        p = {k: per[c, k] for k in ("steps", "idle", "found", "failures", "failures idle", "repaired")}
        print(f"  {c}: {p}")
    print("  searches:", {way: steps[f"searches {way}"] for way in ("push", "idle", "none", "lookup", "same")})
    print("  controls:", {k: steps[k] for k in ("same finds", "same only", "greedy fails", "greedy wrong", "links stop", "links wrong")})
    print("  ms:", ", ".join(f"{way} {ms[way]:.2f}" for way in WAYS))
    print("  slower than push:", ", ".join(f"{way} {slower[way]} by {loss[way]:.2f}" for way in ("idle", "none", "lookup")))
    return {way: ms[way] / ms["push"] for way in ("idle", "none", "lookup")}


def trial_rows(text: str) -> list[tuple[list[int], int]]:
    return [(list(map(int, cs.split(","))), int(k)) for cs, k in (row.split(":") for row in text.split(";"))]


def main() -> None:
    where = Path(sys.argv[1])
    for which in ("grow", "retry"):
        ratios = [show(where, name, which, limit) for name in SETS for limit in (200, 6)]
        for way in ("idle", "none", "lookup"):
            xs = [r[way] for r in ratios]
            print(f"\n{which}, {way} against push: {min(xs):.2f} to {max(xs):.2f} of the time, less in {sum(x < 1 for x in xs)} of {len(xs)}")


if __name__ == "__main__":
    main()
