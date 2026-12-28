#!/usr/bin/env python3
"""Step M169: reads the records of `orders.sh` and says which rules S1 to S4 of PROTOCOL.md hold.

    orders.py DIR"""
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path

from evidence import PAIRS, PARTS, RATES, RECAST, RULED, SETS, WAYS, Part, Parting, Time, at, follow, lines, total

FOUR = ("fresh", "shared", "kept", "spare")
BOTH = (*FOUR, *(f"{w}, all" for w in FOUR))


def clocks_of(where: Path) -> dict[tuple[str, Part, str], list[Time]]:
    out: dict[tuple[str, Part, str], list[Time]] = {}
    for name, kind, limit, _, rate, *xs in lines(where / "times-orders.tsv.xz"):
        vs = list(map(int, xs))
        out.setdefault((name, (kind, limit), rate), []).append(Time(dict(zip(BOTH, vs[:8], strict=True)), dict(zip(BOTH, vs[8:], strict=True))))
    return out


def main() -> None:
    where = Path(sys.argv[1])
    partings: dict[tuple[str, str], Counter[Parting]] = {}
    moments: dict[tuple[str, str], Counter[Parting]] = {}
    left, whole = follow(where, {}, {}), follow(where, partings, moments, "trace-all.tsv.xz")
    clocks = clocks_of(where)
    assert set(left) == set(whole) == set(clocks)
    for title, sets in (("step M160's sets", SETS[:-1]), ("the unseen set", SETS[-1:]), ("everything", SETS)):
        print(f"\n== {title}, all kinds")
        for rate in RATES:
            a: Counter[str] = Counter()
            b: Counter[str] = Counter()
            for part in PARTS:
                a.update(total(left, part, rate, sets))
                b.update(total(whole, part, rate, sets))
            print(f"  {rate}%: moments {a['moments']}, no solution {a['none']}; known by any without the first unknown {a['known by any']}, with it {b['known by any']}")
            for w in WAYS:
                print(f"    {w}: knows {a[f'{w} knows']}, with all {b[f'{w} knows']}; misses {a[f'{w} missed']}, with all {b[f'{w} missed']}; asked and missed {a[f'{w} asked and missed']}, with all {b[f'{w} asked and missed']}; "
                      f"without a derivation {a[f'{w} has none']}, with all {b[f'{w} has none']}; runs {a[f'{w} runs']}, with all {b[f'{w} runs']}")
    print("\n== where two ways part, with all")
    for x, y in PAIRS:
        print(f"  {x} and not {y}: {sum(moments.get((x, y), Counter()).values())} moments, {sum(partings.get((x, y), Counter()).values())} places")
    print("\n== with all: lines and bits")
    for part in PARTS:
        c = total(whole, part, "100", SETS)
        print(f"  {part[0]}, {part[1]}: " + ", ".join(f"{w} lines {c[f'{w} lines'] / max(1, c[f'{w} proves']):.2f}, at most {c[f'{w} most lines']}, bits {c[f'{w} most bits']}" for w in ("fresh", "shared", "kept", "spare")))
    print("\n== time against fresh without the first unknown: " + ", ".join(BOTH))
    for part in PARTS:
        for rate in RATES:
            cs = [c for name in SETS for c in clocks[name, part, rate]]
            print(f"  {part[0]}, {part[1]}, {rate}%: " + " ".join(f"{sum(c.ns[w] for c in cs) / sum(c.ns['fresh'] for c in cs):.3f}" for w in BOTH) +
                  "; objects " + " ".join(f"{sum(c.objects[w] for c in cs) / sum(c.objects['fresh'] for c in cs):.3f}" for w in BOTH))
    print("\n== rules")
    four = (*RULED, RECAST)

    def rule(name: str, limit: float, of: Callable[[Part, str], dict[str, float]]) -> None:
        for rate in RATES:
            values = {k: v for part in four for k, v in of(part, rate).items()}
            bad = {k: round(v, 3) for k, v in values.items() if v > limit}
            print(f"  {name}, {rate}%: {not bad}, from {min(values.values()):.3f} to {max(values.values()):.3f}, {len(bad)} of {len(values)} fail" + (f": {bad}" if bad else ""))

    for rate in RATES:
        a, b = Counter(), Counter()
        for part in PARTS:
            a.update(total(left, part, rate, SETS))
            b.update(total(whole, part, rate, SETS))
        print(f"  S1 kept with all misses at most half, {rate}%: {2 * b['kept missed'] <= a['kept missed']}, {b['kept missed']} of {a['kept missed']}")
    for w in ("kept", "spare"):
        rule(f"S2 {w} with all against kept, 1.02", 1.02, lambda part, rate: {f"{name} {part[0]}": sum(c.ns[f"{w}, all"] for c in clocks[name, part, rate]) / sum(c.ns["kept"] for c in clocks[name, part, rate]) for name in SETS})
        rule(f"S3 {w} with all against kept, 95th percentile, 1.10", 1.10, lambda part, rate: {part[0]: at([c.ns[f"{w}, all"] / c.ns["kept"] for name in SETS for c in clocks[name, part, rate] if c.ns["kept"] >= 100_000], 0.95)})
    every = [c for cs in clocks.values() for c in cs]
    print(f"  most lost by kept with all against kept in a stream: {max(c.ns['kept, all'] - c.ns['kept'] for c in every) / 1e3:.0f} us, most won {max(c.ns['kept'] - c.ns['kept, all'] for c in every) / 1e3:.0f} us")
    print(f"  S4 no request without a derivation: {not any(t['kept has none'] for t in whole.values())}; largest number {max(t['kept most bits'] for t in whole.values())} bits")


if __name__ == "__main__":
    main()
