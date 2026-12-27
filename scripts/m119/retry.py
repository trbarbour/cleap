#!/usr/bin/env python3
"""Step M119: checks the runs of `m119` without Lean and adds them up.

    retry.py DIR

The attempts that stand are counted again from the rows. Every active fact after an edit is tried at all small numbers that satisfy the edited guards."""
import sys
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median

SETS = ("near", "near2", "coupled", "small", "crowded", "later")
EDITS = ("drop", "looser", "tighter", "coefficient", "leave")
WAYS = ("m51", "clear", "named", "exact")
Row = tuple[tuple[int, ...], int]


def row(text: str) -> Row:
    cs, k = text.split(":")
    return tuple(map(int, cs.split(","))), int(k)


def rows(text: str) -> list[Row]:
    return [row(t) for t in text.split(";")] if text else []


def implied(r: Row, t: Row) -> bool:
    return r[1] <= t[1] and all(a <= b for a, b in zip(r[0], t[0], strict=True))


def divided(r: Row, d: int) -> Row:
    return tuple(c // d for c in r[0]), -(-r[1] // d)


@cache
def points(n: int) -> list[tuple[int, ...]]:
    return list(product(range({2: 12, 3: 7, 4: 4}.get(n, 3 if n == 5 else 2)), repeat=n))


def holds(r: Row, y: tuple[int, ...]) -> bool:
    return sum(c * x for c, x in zip(r[0], y, strict=True)) + r[1] <= 0


def show(where: Path, name: str, limit: str) -> dict[str, float]:
    head, *lines = [text.rstrip("\n").split("\t") for text in (where / f"{name}.{limit}").open()]
    assert len(set(head)) == len(head)
    without = [line for line in lines if len(line) == 3]
    cases = [dict(zip(head, line, strict=True)) for line in lines if len(line) != 3]
    ms: dict[str, float] = dict.fromkeys(WAYS, 0.0)
    objects: Counter[str] = Counter()
    worst: dict[str, list[float]] = {"named": [], "exact": []}
    total: Counter[str] = Counter()
    per: dict[str, Counter[str]] = {e: Counter() for e in EDITS}
    wrong: dict[str, Counter[str]] = {"unsettled": Counter(), "place": Counter()}
    tried = 0
    for at in cases:
        key = f"{name} {limit} {at['name']} {at['edit']}"
        facts, guards = rows(at["facts"]), rows(at["guards"])
        stand = 0
        for group in at["table"].split(";"):
            r, _, ds = group.partition("/")
            stand += sum(any(implied(divided(row(r), int(d)), f) for f in facts) for d in ds.split(",") if d)
        assert stand == int(at["exact"]), key
        for y in points(int(at["unknowns"])):
            if all(holds(g, y) for g in guards):
                tried += 1
                assert all(holds(f, y) for f in facts), key
        counts = Counter({"cases": 1, "attempts": int(at["attempts"]), "named": int(at["named"]), "exact": int(at["exact"]),
                          "lines0": int(at["lines0"]), "lines": int(at["lines"]), "another reply": at["before"] != at["m51 reply"]})
        for w in WAYS:
            looked, skipped, lost = map(int, at[f"{w} work"].split(","))
            counts += Counter({f"{w} looked": looked, f"{w} skipped": skipped, f"{w} lost": lost})
            ms[w] += median(map(int, at[f"{w} ns"].split(","))) / 1e6
        for w in worst:
            worst[w].append(median(map(int, at[f"{w} ns"].split(","))) / median(map(int, at["clear ns"].split(","))))
        for w, k in zip(WAYS, map(int, at["objects"].split(",")), strict=True):
            objects[w] += k
        total += counts
        per[at["edit"]] += counts
        for w, c in wrong.items():
            c[at[w] if at[w] in ("same", "other facts") else "another reply"] += 1
            if at[w] not in ("same", "other facts"):
                c[f"{at['m51 reply'].split()[0]} -> {at[w].split()[0]}"] += 1
    print(f"\n== {name}, {limit} facts: {len(lines) - len(cases) + len({at['name'] for at in cases})} requests, {len(without)} without divisions, {len(cases)} cases; {tried} points tried")
    if not cases:
        return {}
    for e, c in [*per.items(), ("all", total)]:
        if c["cases"]:
            print(f"  {e}: {c['cases']} cases, another reply {c['another reply']}; lines {c['lines']} of {c['lines0']}; attempts {c['attempts']}, named {c['named']}, exact {c['exact']} ({c['exact'] / c['attempts']:.2f}); "
                  f"looked: clear {c['clear looked']}, named {c['named looked']}, exact {c['exact looked']} ({c['exact looked'] / max(1, c['clear looked']):.2f}); "
                  f"left out: clear {c['clear skipped']}, exact {c['exact skipped']}; lost on the way: clear {c['clear lost']}, exact {c['exact lost']}")
    print("  ms:", ", ".join(f"{w} {ms[w]:.1f}" for w in WAYS), "; against clear:", ", ".join(f"{w} {ms[w] / ms['clear']:.3f}" for w in WAYS))
    for w, xs in worst.items():
        xs.sort()
        print(f"  {w}/clear per case: median {median(xs):.2f}, 95th percentile {xs[int(0.95 * (len(xs) - 1))]:.2f}, largest {xs[-1]:.2f}; slower {sum(x > 1 for x in xs)}, faster {sum(x < 1 for x in xs)}")
    print("  objects against clear:", ", ".join(f"{w} {objects[w] / objects['clear']:.3f}" for w in WAYS))
    for w, c in wrong.items():
        print(f"  {w}: {dict(c)}")
    return {"cases": len(cases), "fewer": 1 - total["exact looked"] / max(1, total["clear looked"]), "named": total["named"] / max(1, total["exact"]),
            "time": min(ms["named"], ms["exact"]) / ms["clear"]}


def main() -> None:
    where = Path(sys.argv[1])
    found = {(limit, name): show(where, name, limit) for limit in ("60", "15") for name in SETS}
    print()
    for (limit, name), f in found.items():
        if f and f["cases"] >= 100:
            print(f"{limit} facts, {name}: {f['fewer']:.3f} fewer divisions; named keeps {f['named']:.3f} of exact; best time {f['time']:.3f} of clear")


if __name__ == "__main__":
    main()
