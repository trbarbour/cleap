#!/usr/bin/env python3
"""Step M65: the tables of doc/reports/REPORT-M65.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt

Each triple is the median, the 95th percentile and the most, in milliseconds."""
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from statistics import median

ARMS = ("today", "exact", "core")
STEPS = {"today": ("read by Meta", "confirm", "of it the kernel"), "exact": ("elaborate", "read by Meta", "decode, message", "statement", "kernel")}
STEPS["core"] = STEPS["exact"]


@dataclass(frozen=True)
class Timed:
    """One request by one arm, in milliseconds, with the steps of STEPS."""
    how: str
    total: float
    steps: tuple[float, ...]
    text: str
    kilobytes: int = 0


def rows(path: Path) -> list[list[str]]:
    return [x.split("\t") for x in path.read_text().splitlines()]


def steps(text: str) -> tuple[float, ...]:
    return tuple(int(x) / 1000 for x in text.split()) or (0.0,) * 5


def spread(xs: Iterable[float]) -> str:
    ys = sorted(xs)
    assert ys
    return f"{median(ys):8,.0f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:8,.0f} {ys[-1]:8,.0f}   total {sum(ys) / 1000:7.1f} s"


def table(name: str, plans: dict[str, Callable[[str], float]], keys: list[str]) -> None:
    print(f"\n{name}, {len(keys)} requests")
    if keys:
        for plan, cost in plans.items():
            print(f"  {plan:44} {spread(map(cost, keys))}")


def step(arm: str, i: int, at: Callable[[str, str], Timed]) -> Callable[[str], float]:
    return lambda k: at(k, arm).steps[i]


def whole(arm: str, at: Callable[[str, str], Timed]) -> Callable[[str], float]:
    return lambda k: at(k, arm).total


def compared(name: str, keys: list[str], at: Callable[[str, str], Timed]) -> None:
    table(f"{name}: whole command", {a: whole(a, at) for a in ARMS}, keys)
    table(f"{name}: steps", {f"{a}: {n}": step(a, i, at) for a in ARMS for i, n in enumerate(STEPS[a])}, keys)
    for arm in ARMS[1:]:
        lost = sorted(((at(k, arm).total - at(k, "today").total, k) for k in keys), reverse=True)
        print(f"\n  {arm}: median ratio {median(at(k, arm).total / at(k, 'today').total for k in keys):.2f}, slower on {sum(x > 0 for x, _ in lost)}, "
              f"by over 100 ms on {sum(x > 100 for x, _ in lost)}; the worst:")
        for x, k in lost[:4]:
            print(f"    {x:6.0f} ms  {k}  (reading {at(k, 'today').steps[0]:.0f} and {at(k, arm).steps[1]:.0f}, kernel {at(k, 'today').steps[2]:.0f} and {at(k, arm).steps[4]:.0f})")


def client(path: Path) -> None:
    runs: dict[tuple[str, str], list[Timed]] = defaultdict(list)
    for _, key, arm, how, all_, parts, text in rows(path):
        runs[key, arm].append(Timed(how, int(all_) / 1000, steps(parts), text))
    assert all(len(r) == 3 for r in runs.values())
    keys = list(dict.fromkeys(k for k, _ in runs))
    assert len(keys) == 216
    print("client: outcomes", dict(Counter((arm, r.how) for (_, arm), rs in runs.items() for r in rs)))
    print("client: requests with one message in all runs:", sum(len({r.text for a in ARMS for r in runs[k, a]}) == 1 for k in keys))

    def middle(k: str, arm: str) -> Timed:
        rs = runs[k, arm]
        n = min(len(r.steps) for r in rs)
        return Timed("shown", median(r.total for r in rs), tuple(median(r.steps[i] for r in rs) for i in range(n)), rs[0].text)

    done = {(k, a): middle(k, a) for k, a in runs}
    compared("client", keys, lambda k, a: done[k, a])
    for name, low, high in (("under 100 ms", 0.0, 100.0), ("100 ms to 1 s", 100.0, 1000.0), ("1 s or more", 1000.0, float("inf"))):
        table(f"client: today reads for {name}", {a: whole(a, lambda k, a: done[k, a]) for a in ARMS}, [k for k in keys if low <= done[k, "today"].steps[0] < high])


def repeats(first: Path, more: Path) -> None:
    """The requests that ran eleven times. The spread is from the third smallest to the third largest of the differences between two arms of one run."""
    runs: dict[tuple[str, str], dict[str, float]] = defaultdict(dict)
    steps_: dict[tuple[str, str], list[tuple[float, ...]]] = defaultdict(list)
    chosen = {x[1] for x in rows(more)}
    for at, path in enumerate((first, more)):
        for repeat, key, arm, _, all_, parts, _ in rows(path):
            if key in chosen:
                runs[key, arm][f"{at}/{repeat}"] = int(all_) / 1000
                steps_[key, arm].append(steps(parts))
    assert all(len(r) == 11 for r in runs.values())
    print(f"\nclient: {len(chosen)} requests eleven times; medians of today, and what an arm adds: of the medians, and the spread within a run; what the kernel adds")
    for key in sorted(chosen, key=lambda k: median(runs[k, "today"].values()) - median(runs[k, "exact"].values())):
        today = runs[key, "today"]
        line = f"  {median(today.values()):6.0f}"
        for arm in ARMS[1:]:
            ds = sorted(x - today[r] for r, x in runs[key, arm].items())
            kernel = median(x[4] for x in steps_[key, arm]) - median(x[2] for x in steps_[key, "today"])
            line += f"   {arm} {median(runs[key, arm].values()) - median(today.values()):+6.0f} ({ds[2]:+.0f} to {ds[-3]:+.0f}; {kernel:+.0f})"
        print(f"{line}  {key}")


def limits(path: Path) -> None:
    lines = rows(path)
    how = {(x[1], x[2]): x[3] for x in lines if x[0] == "0"}
    keys = list(dict.fromkeys(k for k, _ in how))
    print("\ndefault heartbeat limit: outcomes", dict(Counter(tuple(how[k, a] for a in ARMS) for k in keys)))
    for x in lines:
        if x[0] == "WHY":
            print("  ", x[1], x[2], x[3][:150])


def controls(path: Path) -> None:
    count: dict[str, Counter[str]] = defaultdict(Counter)
    for _, way, part, changed, verdict in rows(path):
        count[part][f"{way} {verdict}" if way != "-" else "the same"] += 1
    print("\ncontrols")
    for part, c in count.items():
        print(f"  {part:16} {dict(c)}")


def generated(path: Path) -> None:
    runs: dict[tuple[str, str], Timed] = {}
    for source, key, arm, how, total, parts, text, _, kilobytes in rows(path):
        runs[f"{source}:{key}", arm] = Timed(how, int(total) / 1000, steps(parts), text, int(kilobytes))
    keys = list(dict.fromkeys(k for k, _ in runs))
    print(f"\ngenerated: {len(keys)} requests; outcomes {ARMS}:", dict(Counter(tuple(runs[k, a].how for a in ARMS) for k in keys)))
    every = [k for k in keys if all(runs[k, a].how == "shown" for a in ARMS)]
    print("generated: the same message:", sum(len({runs[k, a].text for a in ARMS}) == 1 for k in every), "of", len(every))
    compared("generated, all show", every, lambda k, a: runs[k, a])
    only = [k for k in keys if runs[k, "today"].how != "shown" and runs[k, "exact"].how == runs[k, "core"].how == "shown"]
    table("generated, not shown by today's command", {a: whole(a, lambda k, a: runs[k, a]) for a in ARMS[1:]}, only)
    table("generated, all show: memory of the process in MB", {a: (lambda a: lambda k: runs[k, a].kilobytes / 1024)(a) for a in ARMS}, every)


if __name__ == "__main__":
    here = Path(sys.argv[1])
    client(here / "client.tsv")
    repeats(here / "client.tsv", here / "repeats.tsv")
    limits(here / "limits.tsv")
    controls(here / "controls.tsv")
    generated(here / "generated.tsv")
    print("\nlarge inputs")
    for request, size, command, code, ms, first in rows(here / "large.tsv"):
        print(f"  {request:5} {int(size):9,} {command:16} exit {code:>3} {int(ms):7,} ms  {first}")
