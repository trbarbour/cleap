#!/usr/bin/env python3
"""Step M133: checks the runs of `m133` and adds them up.

    first.py DIR"""
import sys
from collections.abc import Callable
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETS = ("near", "near2", "crowded", "coupled", "small", "units", "twos", "nines", "sixties")
LIMITS = ("60", "15")
ORDERS = ("line", "look", "twice")
GROUPS = ((10, "below 10"), (50, "below 50"), (200, "below 200"), (10**9, "200 or more"))


class Case(NamedTuple):
    key: str
    counts: dict[str, int]
    ns: dict[str, float]
    objects: dict[str, int]


class Summary(NamedTuple):
    fair: float
    look: float
    twice: float
    objects: float
    tail: float


def read(path: Path) -> list[Case]:
    head, *lines = [text.rstrip("\n").split("\t") for text in path.open()]
    assert len(set(head)) == len(head)
    out: list[Case] = []
    for line in lines:
        at = dict(zip(head, line, strict=True))
        c = Case(f"{path.name} {at['name']} {at['edit']}", {k: int(at[k]) for k in head[3:12]},
                 {k.removesuffix(" ns"): median(map(int, v.split(","))) for k, v in at.items() if k.endswith(" ns")},
                 {k.removesuffix(" objects"): int(v) for k, v in at.items() if k.endswith(" objects")})
        n = c.counts
        # `vain` in the module: each vain division makes the archive again with one or two lines more.
        assert n["carried"] + n["vain"] <= n["made"] <= n["carried"] + 2 * n["vain"], c.key
        assert n["vain"] <= n["divisions"], c.key
        out.append(c)
    return out


def ratio(cases: list[Case], a: str, b: str, of: Callable[[Case], dict[str, float]] | Callable[[Case], dict[str, int]]) -> float:
    return sum(of(c)[a] for c in cases) / max(1, sum(of(c)[b] for c in cases))


def at(xs: list[float], share: float) -> float:
    return sorted(xs)[int(share * (len(xs) - 1))]


def show(name: str, limit: str, cases: list[Case]) -> Summary:
    n = {k: sum(c.counts[k] for c in cases) for k in cases[0].counts}
    none = [c for c in cases if c.counts["divisions"] == 0]
    print(f"\n== {name}, {limit} facts: {len(cases)} cases, {len(none)} without divisions; divisions {n['divisions']}, vain {n['vain']} ({n['vain'] / max(1, n['divisions']):.2f}); "
          f"lines there at a vain one {n['carried'] / max(1, n['vain']):.1f}; lines made for them {n['made']}, kept at the end {n['last lines']}; evictions {n['evicted']}")
    for kind, group in (("all", cases), ("without divisions", none), ("vain only", [c for c in cases if c.counts["divisions"] == c.counts["vain"] > 0])):
        if group:
            print(f"  {kind}: {len(group)} cases, line {sum(c.ns['line'] for c in group) / 1e6:.1f} ms; time against line: m51 {ratio(group, 'm51', 'line', lambda c: c.ns):.3f}, "
                  f"look {ratio(group, 'look', 'line', lambda c: c.ns):.3f}, twice {ratio(group, 'twice', 'line', lambda c: c.ns):.3f}; "
                  f"objects: m51 {ratio(group, 'm51', 'line', lambda c: c.objects):.3f}, look {ratio(group, 'look', 'line', lambda c: c.objects):.3f}, twice {ratio(group, 'twice', 'line', lambda c: c.objects):.3f}")
    print(f"  the divisions by themselves: line {sum(c.ns['line pass'] for c in cases) / 1e6:.1f} ms, {ratio(cases, 'line pass', 'line', lambda c: c.ns):.3f} of the search; "
          f"look {ratio(cases, 'look pass', 'line pass', lambda c: c.ns):.3f}, twice {ratio(cases, 'twice pass', 'line pass', lambda c: c.ns):.3f}; "
          f"objects: look {ratio(cases, 'look pass', 'line pass', lambda c: c.objects):.3f}, twice {ratio(cases, 'twice pass', 'line pass', lambda c: c.objects):.3f}")
    long = [c.ns["look"] / c.ns["line"] for c in cases if c.ns["line"] >= 1e5]
    if long:
        print(f"  look/line in the {len(long)} cases of 0.1 ms or more: median {at(long, 0.5):.2f}, 5th percentile {at(long, 0.05):.2f}, 95th {at(long, 0.95):.2f}, largest {max(long):.2f}; "
              f"slower {sum(x > 1 for x in long)}, faster {sum(x < 1 for x in long)}")
    best = max(cases, key=lambda c: c.ns["line"] - c.ns["look"])
    print(f"  most saved in one search: {(best.ns['line'] - best.ns['look']) / 1e6:.1f} ms of {best.ns['line'] / 1e6:.1f} ({best.key}); more objects than line: {sum(c.objects['look'] > c.objects['line'] for c in cases)} cases")
    return Summary(ratio(cases, "m51", "line", lambda c: c.ns), ratio(cases, "look", "line", lambda c: c.ns), ratio(cases, "twice", "line", lambda c: c.ns),
                   ratio(cases, "look", "line", lambda c: c.objects), at(long, 0.95) if long else 1.0)


def main() -> None:
    where = Path(sys.argv[1])
    cases = {(limit, name): read(where / f"{name}.{limit}") for limit in LIMITS for name in SETS}
    found = {key: show(key[1], key[0], cs) for key, cs in cases.items()}
    print("\n== by the lines of the archive at a vain division")
    low = 0
    everything = [c for cs in cases.values() for c in cs if c.counts["vain"]]
    for high, title in GROUPS:
        group = [c for c in everything if low <= c.counts["carried"] / c.counts["vain"] < high]
        low = high
        if group:
            print(f"  {title}: {len(group)} cases, {sum(c.counts['vain'] for c in group)} vain divisions; pass: time {ratio(group, 'look pass', 'line pass', lambda c: c.ns):.3f}, "
                  f"objects {ratio(group, 'look pass', 'line pass', lambda c: c.objects):.3f}; search: time {ratio(group, 'look', 'line', lambda c: c.ns):.3f}")
    print()
    for (limit, name), s in found.items():
        print(f"{limit} facts, {name}: R0 {s.fair:.3f} {0.97 <= s.fair <= 1.03}; R1 time {s.look:.3f}, objects {s.objects:.3f} {s.look <= 1.01 and s.objects <= 1}; "
              f"R2 {s.look <= 0.95}; R3 {s.tail:.2f} {s.tail <= 1.05}; R4 {s.twice - s.look:+.3f} {abs(s.twice - s.look) <= 0.01}")
    print(f"R2: {sum(s.look <= 0.95 for s in found.values())} of {len(found)}")


if __name__ == "__main__":
    main()
