#!/usr/bin/env python3
"""Step M47: the tables of doc/reports/REPORT-M47.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt

Each triple is the median, the 95th percentile and the most, in milliseconds. "Simulated" marks a sum of measured steps."""
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from statistics import median

BUDGET = 75.0


@dataclass(frozen=True)
class Timed:
    """One request by one arm, in milliseconds. `today` has the steps read, confirm, kernel; the others elaborate, code, run, convert, kernel."""
    how: str
    total: float
    steps: tuple[float, ...]
    text: str
    kilobytes: int = 0


def rows(path: Path) -> list[list[str]]:
    return [x.split("\t") for x in path.read_text().splitlines()]


def steps(text: str) -> tuple[float, ...]:
    return tuple(int(x) / 1000 for x in text.split()) or (0.0,) * 5


def with_run(ms: tuple[float, ...]) -> tuple[float, ...]:
    """A newer run has the literal and the message as a step of their own, six in all. In the tables they count with the run, as in the first data."""
    match ms:
        case (elaborate, code, run, convert, state, kernel):
            return (elaborate, code, run + convert, state, kernel)
    assert len(ms) in (4, 5)
    return ms


def spread(xs: Iterable[float]) -> str:
    ys = sorted(xs)
    assert ys
    return f"{median(ys):8,.0f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:8,.0f} {ys[-1]:8,.0f}   total {sum(ys) / 1000:7.1f} s"


def table(name: str, plans: dict[str, Callable[[str], float]], keys: list[str]) -> None:
    print(f"\n{name}, {len(keys)} requests")
    if keys:
        for plan, cost in plans.items():
            print(f"  {plan:44} {spread(map(cost, keys))}")


def client(path: Path) -> None:
    runs: dict[tuple[str, str], list[Timed]] = defaultdict(list)
    for _, key, arm, how, whole, parts, text in rows(path):
        runs[key, arm].append(Timed(how, int(whole) / 1000, with_run(steps(parts)), text))
    assert all(len(r) == 3 for r in runs.values())
    keys = list(dict.fromkeys(k for k, _ in runs))
    assert len(keys) == 216
    print("client: outcomes", dict(Counter((arm, r.how) for (_, arm), rs in runs.items() for r in rs)))
    print("client: requests with one message in all runs:", sum(len({r.text for a in ("today", "equation", "parts") for r in runs[k, a]}) == 1 for k in keys))

    def total(k: str, arm: str) -> float:
        return median(r.total for r in runs[k, arm])

    def step(k: str, arm: str, i: int) -> float:
        return median(r.steps[i] for r in runs[k, arm])

    def one(k: str) -> float:
        return total(k, "today") - step(k, "today", 1) + step(k, "equation", 3) + step(k, "equation", 4)

    def budget(k: str, short: Callable[[str], float]) -> float:
        return short(k) if step(k, "today", 0) <= BUDGET else BUDGET + total(k, "equation")

    plans: dict[str, Callable[[str], float]] = {
        "today": lambda k: total(k, "today"),
        "run, one equation": lambda k: total(k, "equation"),
        "run, part by part": lambda k: total(k, "parts"),
        "Meta, one equation (simulated)": one,
        "Meta for 75 ms, else run (simulated)": lambda k: budget(k, lambda k: total(k, "today")),
        "the same, always one equation (simulated)": lambda k: budget(k, one),
    }
    table("client: whole command", plans, keys)
    def each(arm: str, i: int) -> Callable[[str], float]:
        return lambda k: step(k, arm, i)

    table("client: today's steps", {n: each("today", i) for i, n in enumerate(("read by Meta", "confirm", "of it the kernel"))}, keys)
    table("client: steps with one equation", {n: each("equation", i) for i, n in enumerate(("elaborate", "code", "run", "statement", "kernel"))}, keys)
    for name, low, high in (("under 100 ms", 0.0, 100.0), ("100 ms to 1 s", 100.0, 1000.0), ("1 s or more", 1000.0, float("inf"))):
        table(f"client: today reads for {name}", plans, [k for k in keys if low <= step(k, "today", 0) < high])
    for plan in list(plans)[1:]:
        saved = sorted((total(k, "today") - plans[plan](k), k) for k in keys)
        print(f"\n  {plan}: median ratio {median(plans[plan](k) / total(k, 'today') for k in keys):.2f}, slower on {sum(x < 0 for x, _ in saved)}, "
              f"worst losses {', '.join(f'{-x:.0f} ms' for x, _ in saved[:4])}")


def proposing(path: Path) -> None:
    """The steps before the kernel, with the search and the conversion apart."""
    kinds: dict[str, list[tuple[float, ...]]] = defaultdict(list)
    for source, _, _, how, _, step, _ in rows(path):
        assert how == "shown"
        kinds["client" if source == "client" else "generated"].append(steps(step))
    for kind, runs in kinds.items():
        print(f"\nsteps before the kernel, {kind}, {len(runs)} requests, once; milliseconds")
        for i, name in enumerate(("elaborate", "code", "run", "literal and message", "statement")):
            xs = sorted(r[i] for r in runs)
            print(f"  {name:20} {median(xs):8.1f} {xs[-(-95 * len(xs) // 100) - 1]:8.1f} {xs[-1]:8.1f}")


def controls(path: Path) -> None:
    count: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    for key, way, part, changed, how in rows(path):
        assert way == "parts" or (changed == "wrong") == how.startswith("refused"), key
        count[way, part][how if changed == "wrong" else f"{changed}, {how}"] += 1
    print("\ncontrols")
    for (way, part), c in count.items():
        print(f"  {way:9} {part:8} refused {sum(n for h, n in c.items() if h.startswith('refused')):4}   {dict(c)}")


def generated(path: Path) -> None:
    runs: dict[tuple[str, str], Timed] = {}
    keys: list[str] = []
    for source, key, arm, how, total, step, text, _, kilobytes in rows(path):
        k = f"{source}:{key}"
        keys += [k] if k not in keys else []
        runs[k, arm] = Timed(how, int(total) / 1000, with_run(steps(step)), text, int(kilobytes))
    print(f"\ngenerated: {len(keys)} requests; outcomes", dict(Counter((arm, r.how) for (_, arm), r in runs.items())))
    both = [k for k in keys if runs[k, "today"].how == runs[k, "equation"].how == "shown"]
    print("generated: today / run:", dict(Counter((runs[k, "today"].how, runs[k, "equation"].how) for k in keys)))
    print("generated: the same message:", sum(runs[k, "today"].text == runs[k, "equation"].text for k in both), "of", len(both))
    table("generated: both show", {
        "today": lambda k: runs[k, "today"].total,
        "run, one equation": lambda k: runs[k, "equation"].total,
        "today: read by Meta": lambda k: runs[k, "today"].steps[0],
        "today: kernel": lambda k: runs[k, "today"].steps[2],
        "run: the run": lambda k: runs[k, "equation"].steps[2],
        "run: kernel": lambda k: runs[k, "equation"].steps[4],
    }, both)
    only = [k for k in keys if runs[k, "today"].how != "shown" and runs[k, "equation"].how == "shown"]
    table("generated: only the run shows", {"run, one equation": lambda k: runs[k, "equation"].total, "run: the run": lambda k: runs[k, "equation"].steps[2],
                                          "run: kernel": lambda k: runs[k, "equation"].steps[4]}, only)
    losses = sorted(runs[k, "today"].total - runs[k, "equation"].total for k in both)
    print(f"  slower on {sum(x < 0 for x in losses)} of {len(both)}, worst losses {', '.join(f'{-x:.0f} ms' for x in losses[:4])}")
    for arm in ("today", "equation"):
        extra = sorted((runs[k, arm].kilobytes - runs[k, "none"].kilobytes) / 1024 for k in both)
        print(f"  memory beyond a process without the request, {arm}: median {median(extra):,.0f} MB, most {extra[-1]:,.0f} MB")


if __name__ == "__main__":
    here = Path(sys.argv[1])
    client(here / "client.tsv")
    proposing(here / "steps.tsv")
    controls(here / "controls.tsv")
    generated(here / "generated.tsv")
    print("\nlarge inputs")
    for request, size, command, code, ms, first in rows(here / "large.tsv"):
        print(f"  {request:5} {int(size):9,} {command:16} exit {code:>3} {int(ms):7,} ms  {first}")
