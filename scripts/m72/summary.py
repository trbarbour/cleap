#!/usr/bin/env python3
"""Step M72: the tables of doc/reports/REPORT-M72.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt

Each triple is the median, the 95th percentile and the most, in milliseconds."""
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from statistics import median

ARMS = ("today", "core", "worker")
STEPS = ("elaborate", "write the job", "the process, whole", "  of it compiling", "  of it the search", "  of it the text", "decode, message, statement", "kernel")


@dataclass(frozen=True)
class Timed:
    """One request by one arm, in milliseconds."""
    how: str
    total: float
    steps: tuple[float, ...]
    text: str


def rows(path: Path) -> list[list[str]]:
    return [x.split("\t") for x in path.read_text().splitlines()]


def timed(path: Path) -> dict[tuple[str, str], list[Timed]]:
    """The runs of each request by each arm."""
    out: dict[tuple[str, str], list[Timed]] = defaultdict(list)
    for r in rows(path):
        if r[0] == "RUN":
            out[r[2], r[3]].append(Timed(r[4], int(r[5]) / 1000, tuple(int(x) / 1000 for x in r[6].split()), r[7]))
    return out


def spread(xs: Iterable[float]) -> str:
    ys = sorted(xs)
    assert ys
    return f"{median(ys):8,.0f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:8,.0f} {ys[-1]:8,.0f}   total {sum(ys) / 1000:7.1f} s"


def client(out: Path) -> None:
    runs = timed(out / "client.tsv")
    keys = sorted({k for k, _ in runs})
    assert len(keys) == 216 and all(len(runs[k, a]) == 3 for k in keys for a in ARMS)
    print(f"Client requests, {len(keys)}, the median of three runs")
    print("  shown:", {a: sum(all(t.how == "shown" for t in runs[k, a]) for k in keys) for a in ARMS})
    print("  with one message in all arms and runs:", sum(len({t.text for a in ARMS for t in runs[k, a]}) == 1 for k in keys))
    total = {(k, a): median(t.total for t in runs[k, a]) for k in keys for a in ARMS}
    for a in ARMS:
        print(f"  {a:30} {spread(total[k, a] for k in keys)}")
    for i, name in enumerate(STEPS):
        print(f"  worker: {name:28} {spread(median(t.steps[i] for t in runs[k, 'worker']) for k in keys)}")
    for other in ("today", "core"):
        gain = sorted((total[k, other] - total[k, "worker"], k) for k in keys)
        print(f"  the worker is faster than {other} on {sum(g > 0 for g, _ in gain)}; most: {gain[-1][0]:,.0f} ms, {gain[-1][1]}")
        slow = [k for k in keys if total[k, other] > 1000]
        print(f"    of the {len(slow)} where {other} takes over 1 s it is faster on {sum(total[k, 'worker'] < total[k, other] for k in slow)}")


def generated(out: Path) -> None:
    runs = timed(out / "generated.tsv")
    keys = sorted({k for k, _ in runs})
    one = {(k, a): runs[k, a][0] for k in keys for a in ("today", "worker")}
    print(f"\nGenerated requests, {len(keys)}, each in a new process")
    for a in ("today", "worker"):
        print(f"  {a}: {dict(Counter(one[k, a].how for k in keys))}")
    missing = [k for k in keys if one[k, "today"].how != "shown"]
    print(f"  not shown by today's command: {len(missing)}, and of these shown by the worker: {sum(one[k, 'worker'].how == 'shown' for k in missing)}")
    both = [k for k in keys if all(one[k, a].how == "shown" for a in ("today", "worker"))]
    print(f"  shown by both: {len(both)}, with the same message: {sum(one[k, 'today'].text == one[k, 'worker'].text for k in both)}")
    for a in ("today", "worker"):
        print(f"  {a:30} {spread(one[k, a].total for k in both)}")
    print(f"  the worker is faster on {sum(one[k, 'worker'].total < one[k, 'today'].total for k in both)}")
    shown = [k for k in keys if one[k, "worker"].how == "shown"]
    for i, name in enumerate(STEPS):
        print(f"  worker: {name:28} {spread(one[k, 'worker'].steps[i] for k in shown)}")
    for r in rows(out / "generated.tsv"):
        if r[0] == "WHY":
            print("  ", r[1], r[2], r[3][:150])


def limits(out: Path) -> None:
    runs = timed(out / "limits.tsv")
    print("\nUnder Lean's default limit of 200,000 heartbeats (three processes at a time, so without times)")
    client = {k for k, a in runs if a == "core"}
    for name, keys in (("client", client), ("generated", {k for k, _ in runs} - client)):
        for a in ("today", "core", "worker"):
            if all((k, a) in runs for k in keys):
                print(f"  {name:9} {len(keys):3} requests, {a:6} {dict(Counter(runs[k, a][0].how for k in keys))}")
        texts = [{t.text for a in ("today", "core", "worker") for t in runs.get((k, a), []) if t.how == "shown"} for k in keys]
        print(f"  {name:9} two different messages: {sum(len(x) > 1 for x in texts)}")
    first = timed(out / "generated.tsv")
    print(f"  generated, the worker's message differs from the one without the limit: {sum(runs[k, 'worker'][0].text != first[k, 'worker'][0].text for k in {k for k, _ in first})}")


def controls(out: Path) -> None:
    data = rows(out / "controls.tsv")
    print("\nControls: the fault, what came of it on a request with a result and on one without")
    ends: dict[str, list[str]] = defaultdict(list)
    for r in data:
        if r[0] == "CONTROL":
            ends[r[2]].append(f"{r[3]} ({r[5][:70]})")
    for fault, xs in ends.items():
        print(f"  {fault:10} {' | '.join(xs)}")
    after = [r for r in data if r[0] == "AFTER"]
    assert all(r[3] == "shown" and r[5] == "true" for r in after)
    print(f"  after them the same process gave the right message {len(after)} times of {len(after)}")


def large(out: Path) -> None:
    print("\nLarge inputs of sum2: arm, exit code of the process that asked, ms of all, what it said")
    for size, arm, code, ms, text in rows(out / "large.tsv"):
        parts = [x.split() for x in text.split(" | ")]
        said = "; ".join(f"{'then ' if 'after' in p else ''}{next((w for w in p if w in KINDS), '-')}" for p in parts if p[0] == "RUN")
        why = next((x[4:110] for x in text.split(" | ") if x.startswith("WHY")), "")
        print(f"  {int(size):>10,} {arm:7} {code:>4} {int(ms):>7,}  {said or 'nothing'}  {why}")


KINDS = {"shown", "tooLarge", "timeout", "exit", "unable", "tooLong", "malformed", "stale", "truncated", "unread", "refused", "failed", "error"}


if __name__ == "__main__":
    here = Path(sys.argv[1])
    client(here)
    generated(here)
    limits(here)
    controls(here)
    large(here)
    print(f"\nA process that imports the same files and does nothing: {spread(int(r[0]) / 1000 for r in rows(here / 'empty.tsv'))}")
