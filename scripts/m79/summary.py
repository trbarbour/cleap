#!/usr/bin/env python3
"""Step M79: checks the runs of `m79` without Lean, and compares the ways.

    summary.py DIR

DIR is what `run.sh` made. All numbers are put into the guards here, the work must be within the budget, and what is proved must be seen."""
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import NamedTuple

TRAINING = {"M49's sets": ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider", "far"),
            "M62's sets": ("train30", "train100", "train300", "train1000", "train3000", "middle", "steep", "equation")}
UNSEEN = ("close", "between", "remote", "more", "large", "equal", "edge")
TOTAL, RATE, DIVE = 30000, 15, 1500
BOXES = {"dive": 0, "old-200": 200, "new-200": 200, "new-equal": 164, "old-2000": 2000, "new-2000": 2000, "old-alone": 200, "new-alone": 200, "equal-alone": 164}
"""Each new way with the old one that it is compared with."""
PAIRS = {"new-200": "old-200", "new-equal": "old-200", "new-2000": "old-2000", "new-last": "old-last", "new-alone": "old-alone", "equal-alone": "old-alone"}
SAME_WORK = ("new-200", "new-2000", "new-alone")
WAYS = ["dive", "old-200", "new-200", "new-equal", "old-2000", "new-2000", "old-last", "new-last", "old-alone", "new-alone", "equal-alone"]


class Run(NamedTuple):
    origin: str
    boxes: int
    steps: int
    numbers: tuple[int, ...]


type Runs = dict[str, dict[str, Run]]
type Times = dict[str, dict[str, int]]


def replay(where: Path, name: str) -> Runs:
    asked: dict[str, list[tuple[list[int], int]]] = {}
    for text in (where / f"{name}.in").open():
        key, value, _, guards = text.rstrip("\n").split("\t")
        # The sets of steps M30 and M34 ask for a value too, and may ask for several of one system.
        asked[f"{key}={value}"] = [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]
    out: Runs = {}
    for text in (where / f"{name}.replay").open():
        key, way, word, origin, tried, steps, tried2, steps2, says, ys = text.rstrip("\n").split("\t")
        value = key.split("=")[1]
        numbers = tuple(map(int, ys.split(","))) if ys != "-" else ()
        assert (word == "numbers") == bool(numbers) == (origin != "-"), text
        if numbers:
            assert all(sum(c * x for c, x in zip(cs, numbers, strict=True)) + k <= 0 for cs, k in asked[key]) and min(numbers) >= 0, text
            assert says.startswith("result ") and says.endswith(f" at {list(numbers)}"), text
            assert value in ("any", says.split()[1]), text
        else:
            assert says == "-", text
        boxes, work = int(tried) + int(tried2), int(steps) + int(steps2)
        assert boxes + RATE * work <= TOTAL, text
        if way in BOXES:
            assert boxes <= BOXES[way] and int(tried2) == int(steps) == 0, text
        else:
            assert int(steps) <= DIVE and int(tried) == int(steps2) == 0, text
        out.setdefault(key, {})[way] = Run(origin, boxes, work, numbers)
    assert all(list(r) == WAYS for r in out.values())
    for key, r in out.items():
        for new in SAME_WORK:
            old, now = r[PAIRS[new]], r[new]
            # `boxesNew_same`, `boxesNew_less`, `followNew_first`
            assert now.boxes <= old.boxes, (key, new)
            assert old.origin != "boxes" or (now.origin == "boxes" and now.numbers == old.numbers), (key, new)
    return out


def looks(where: Path, names: Iterable[str]) -> None:
    sums: dict[int, list[int]] = {}
    for name in names:
        for text in (where / f"{name}.look").open():
            _, work, *xs = text.rstrip("\n").split("\t")
            assert int(xs[3]) == 0, text  # `last_box`: no complete point is refused
            sums[int(work)] = [a + int(b) for a, b in zip(sums.get(int(work), [0] * 5), [*xs, "1"], strict=True)]
    for allowed, (units, again, points, refused, count) in sorted(sums.items()):
        print(f"  boxes with {allowed}: {count} requests, {units} units, {again} of them to numbers met before ({100 * again / units:.1f}%); complete points tested {points}, refused {refused}")


def spread(xs: Iterable[float]) -> str:
    s = sorted(xs)
    return f"median {s[len(s) // 2]:.1f}, 95% {s[len(s) * 95 // 100]:.1f}, 99% {s[len(s) * 99 // 100]:.1f}, most {s[-1]:.1f}"


def show(title: str, runs: Runs, times: Times, long: bool) -> None:
    never = [k for k, r in runs.items() if not any(x.numbers for x in r.values())]
    print(f"  {len(runs)} requests that step M30 leaves open; no way answers {len(never)} {never[:4]}")
    for way in WAYS:
        old = PAIRS.get(way)
        ms = sum(times[k][way] for k in runs) / 1e6
        line = (f"  {way}: {sum(bool(r[way].numbers) for r in runs.values())} results, {sum(r[way].origin == 'boxes' for r in runs.values())} from the boxes, "
                f"{sum(r[way].boxes for r in runs.values())} units, {sum(r[way].steps for r in runs.values())} steps, {ms:.1f} ms, in vain {sum(times[k][way] for k in never) / 1e6:.1f}")
        if old:
            base = sum(times[k][old] for k in runs) / 1e6
            gained = [k for k, r in runs.items() if r[way].numbers and not r[old].numbers]
            lost = [k for k, r in runs.items() if r[old].numbers and not r[way].numbers]
            other = sum(r[way].numbers != r[old].numbers for r in runs.values() if r[way].numbers and r[old].numbers)
            line += f"; against {old} {100 * (ms / base - 1):+.1f}%, gained {len(gained)} {gained[:3]}, lost {len(lost)} {lost[:3]}, other numbers {other}"
        print(line)
        if long:
            print(f"    microseconds: {spread(times[k][way] / 1000 for k in runs)}")
            if old:
                diff = [(times[k][way] - times[k][old]) / 1000 for k in runs]
                print(f"    difference: quicker {sum(d < 0 for d in diff)} of {len(diff)}, {spread(diff)}, least {min(diff):.1f}")


def main() -> None:
    where = Path(sys.argv[1])
    assert (where / "ways").read_text().split() == WAYS
    groups = {**TRAINING, **{n: (n,) for n in UNSEEN}, "all unseen": UNSEEN}
    for title, names in groups.items():
        print(f"\n== {title}")
        looks(where, names)
        runs: Runs = {}
        times: Times = {}
        for name in names:
            r = replay(where, name)
            t = {f[0]: dict(zip(WAYS, map(int, f[1:]), strict=True)) for f in (x.rstrip("\n").split("\t") for x in (where / f"{name}.time").open())}
            assert t.keys() == r.keys()
            runs |= {f"{name}/{k}": x for k, x in r.items()}
            times |= {f"{name}/{k}": x for k, x in t.items()}
        show(title, runs, times, title not in UNSEEN)


if __name__ == "__main__":
    main()
