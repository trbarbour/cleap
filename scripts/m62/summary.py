#!/usr/bin/env python3
"""Step M62: checks the runs of `m62` without Lean, and compares the ways.

    summary.py DIR

DIR is what `run.sh` made. All numbers are put into the guards here, each plan is worked out again from the guards, and the work must be within the budget."""
import sys
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import NamedTuple

TRAINING = ("train30", "train100", "train300", "train1000", "train3000")
UNSEEN = ("middle", "base", "rows", "whole", "steep", "sparse", "equation")
TOTAL, RATE, LOOK = 30000, 15, 2
OLD = "boxes-200"

type Row = tuple[list[int], int]


def constant(rows: list[Row]) -> bool:
    return all(abs(k) <= 40 for _, k in rows)


def ratio(rows: list[Row]) -> bool:
    return all(abs(k) <= 8 * max(map(abs, cs)) for cs, k in rows)


def reach(rows: list[Row]) -> bool:
    return all(k <= -8 * sum(c for c in cs if c < 0) for cs, k in rows if k > 0)


FIXED = {"boxes-0": "boxes 0", "boxes-20": "boxes 20", OLD: "boxes 200", "boxes-2000": "boxes 2000", "dive-1500": "dive 1500"}
CHOICES: dict[str, tuple[Callable[[list[Row]], bool], str, str]] = {
    "constant-40": (constant, "boxes 2000", "boxes 20"), "ratio-8": (ratio, "boxes 2000", "boxes 20"),
    "reach-8": (reach, "boxes 2000", "boxes 20"), "reach-8-dive": (reach, "boxes 2000", "dive 1500")}
WAYS = [*FIXED, *CHOICES]


class Run(NamedTuple):
    plan: str
    origin: str
    cost: int
    numbers: tuple[int, ...]


type Runs = dict[str, dict[str, Run]]
type Times = dict[str, dict[str, int]]


def replay(where: Path, name: str) -> Runs:
    asked: dict[str, list[Row]] = {}
    for text in (where / f"{name}.in").open():
        key, value, _, guards = text.rstrip("\n").split("\t")
        assert value == "any" and key not in asked
        asked[key] = [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]
    out: Runs = {}
    for text in (where / f"{name}.replay").open():
        key, way, plan, word, origin, tried, steps, tried2, steps2, says, ys = text.rstrip("\n").split("\t")
        rows = asked[key]
        numbers = tuple(map(int, ys.split(","))) if ys != "-" else ()
        assert (word == "numbers") == bool(numbers) == (origin != "-"), text
        if numbers:
            assert all(sum(c * x for c, x in zip(cs, numbers, strict=True)) + k <= 0 for cs, k in rows) and min(numbers) >= 0, text
            assert says == f"result {numbers[0]} at {list(numbers)}", text
        else:
            assert says == "-", text
        if way in CHOICES:
            feature, near, far = CHOICES[way]
            assert plan == (near if feature(rows) else far), text
        else:
            assert plan == FIXED[way], text
        kind, share = plan.split()
        first, second = (int(tried), int(steps)), (int(tried2), int(steps2))
        assert first[0 if kind == "boxes" else 1] <= int(share) and first[1 if kind == "boxes" else 0] == 0, text
        assert origin in ("-", kind) or first != (0, 0) or share == "0", text
        assert origin != kind or second == (0, 0), text
        cost = (LOOK if way in CHOICES else 0) + first[0] + second[0] + RATE * (first[1] + second[1])
        assert cost <= TOTAL, text
        if kind == "boxes" and 0 < max(numbers, default=0) and origin == "boxes":
            assert int(tried) <= int(share)
        out.setdefault(key, {})[way] = Run(plan, origin, cost, numbers)
    assert all(list(r) == WAYS for r in out.values())
    # `reach` far says that no solution has all its numbers up to 8
    for key, r in out.items():
        if not reach(asked[key]):
            assert all(max(x.numbers) > 8 for x in r.values() if x.numbers), key
    return out


def spread(xs: Iterable[float]) -> str:
    s = sorted(xs)
    return f"median {s[len(s) // 2]:.1f}, 95% {s[len(s) * 95 // 100]:.1f}, 99% {s[len(s) * 99 // 100]:.1f}, most {s[-1]:.1f}"


def show(title: str, runs: Runs, times: Times) -> None:
    solved = {k for k, r in runs.items() if any(x.numbers for x in r.values())}
    never = [k for k in runs if k not in solved]
    print(f"\n== {title}: {len(runs)} requests that step M30 leaves open; no way answers {len(never)} {never[:8]}")
    base = sum(times[k][OLD] for k in runs)
    for way in WAYS:
        found = [k for k, r in runs.items() if r[way].numbers]
        ms = sum(times[k][way] for k in runs) / 1e6
        gained = [k for k in found if not runs[k][OLD].numbers]
        lost = [k for k, r in runs.items() if r[OLD].numbers and not r[way].numbers]
        both = [k for k in found if runs[k][OLD].numbers]
        diff = [(times[k][way] - times[k][OLD]) / 1000 for k in runs]
        near = f"near {sum(r[way].plan == 'boxes 2000' for r in runs.values())}, " if way in CHOICES else ""
        print(f"  {way}: {len(found)} results, {ms:.1f} ms ({100 * ms * 1e6 / base - 100:+.1f}%), cost {sum(r[way].cost for r in runs.values())}; {near}"
              f"from the boxes {sum(r[way].origin == 'boxes' for r in runs.values())}; without an answer {sum(times[k][way] for k in never) / 1e6:.1f} ms")
        print(f"    microseconds: {spread(times[k][way] / 1000 for k in runs)}")
        if way != OLD:
            print(f"    against {OLD}: gained {len(gained)} {gained[:5]}, lost {len(lost)} {lost[:5]}, other numbers {sum(runs[k][way].numbers != runs[k][OLD].numbers for k in both)}"
                  f" of {len(both)}; quicker {sum(d < 0 for d in diff)}; difference {spread(diff)}, least {min(diff):.1f}")
    best = {k: min((not r[w].numbers, times[k][w]) for w in WAYS) for k, r in runs.items()}
    print(f"  the best way for each request, known afterwards: {sum(not b[0] for b in best.values())} results, {sum(b[1] for b in best.values()) / 1e6:.1f} ms")


def main() -> None:
    where = Path(sys.argv[1])
    assert (where / "ways").read_text().split() == WAYS
    runs: dict[str, Runs] = {}
    times: dict[str, Times] = {}
    for name in (*TRAINING, *UNSEEN):
        runs[name] = replay(where, name)
        times[name] = {f[0]: dict(zip(WAYS, map(int, f[1:]), strict=True)) for f in (t.rstrip("\n").split("\t") for t in (where / f"{name}.time").open())}
        assert times[name].keys() == runs[name].keys()

    def join(names: Iterable[str]) -> tuple[Runs, Times]:
        names = list(names)
        return {f"{n}/{k}": r for n in names for k, r in runs[n].items()}, {f"{n}/{k}": t for n in names for k, t in times[n].items()}

    show("training, new systems", *join(TRAINING))
    for name in UNSEEN:
        show(name, runs[name], times[name])
    show("all unseen", *join(UNSEEN))
    print("\n== scaled systems against their originals, for the requests that are open in both")
    for name, letter in (("rows", "R"), ("whole", "W")):
        pairs = [(runs["base"]["B" + k[1:]], r) for k, r in runs[name].items() if "B" + k[1:] in runs["base"]]
        print(f"  {name}: {len(runs[name])} open, {len(pairs)} of them in `base` too")
        for way in WAYS:
            print(f"    {way}: another plan {sum(a[way].plan != b[way].plan for a, b in pairs)}, other numbers {sum(a[way].numbers != b[way].numbers for a, b in pairs)},"
                  f" cost {sum(a[way].cost for a, _ in pairs)} and {sum(b[way].cost for _, b in pairs)}")


if __name__ == "__main__":
    main()
