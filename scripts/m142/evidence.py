#!/usr/bin/env python3
"""Step M142: reads the records of a run of `run.sh`, checks them, adds them up and says which rules of PROTOCOL.md hold.

    evidence.py DIR"""
import lzma
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

SETS = ("fresh", "unit", "sparse", "difference", "mixed", "later", "held")
PARTS = (("turns", "200"), ("seeds", "200"), ("edit", "200"), ("grow", "200"), ("turns", "20"), ("seeds", "20"))
RULED = PARTS[:3]
RATES = ("0", "10", "100")
WAYS = ("fresh", "names", "how", "both")
Part = tuple[str, str]


class Time(NamedTuple):
    key: str
    ns: dict[str, int]
    objects: dict[str, int]


class Tally(NamedTuple):
    moments: Counter[str]
    classes: Counter[tuple[str, str, str]]


def lines(path: Path) -> Iterator[list[str]]:
    with lzma.open(path, "rt") as f:
        for text in f:
            yield text.rstrip("\n").split("\t")


def follow(where: Path) -> dict[tuple[str, Part, str], Tally]:
    """What happened at each moment. The four ways of a stream and a rate stand one after the other."""
    out: dict[tuple[str, Part, str], Tally] = {}
    source = lines(where / "trace.tsv.xz")
    for first in source:
        group = [first, *(next(source) for _ in WAYS[1:])]
        name, kind, limit, stream, rate = first[:5]
        assert all(g[:5] == first[:5] and g[7] == first[7] and g[5] == way for g, way in zip(group, WAYS, strict=True)), stream
        tally = out.setdefault((name, (kind, limit), rate), Tally(Counter(), Counter()))
        seen = [g[6].split(" ") for g in group]
        classes = ["start", *first[7].split(" ")]
        for i, (what, *codes) in enumerate(zip(classes, *seen, strict=True)):
            gone = [c[0] != "." for c in codes]
            asked = codes[0][2] != "-"
            assert all((c[2] != "-") == asked for c in codes), stream
            # `State.finds`: nothing is missed that a new run finds.
            assert not gone[0] or all(gone), stream
            c = tally.moments
            c["moments"] += 1
            c["asked"] += asked
            c["known by any"] += any(gone)
            c["names knows, how not"] += gone[1] > gone[2]
            c["how knows, names not"] += gone[2] > gone[1]
            c["names knows, both not"] += gone[1] > gone[3]
            for j, way in enumerate(WAYS):
                c[f"{way} knows"] += gone[j]
                c[f"{way} runs"] += codes[j][1] == "r"
                c[f"{way} proves"] += codes[j][2] == "p"
                c[f"{way} has none"] += codes[j][2] == "x"
                if codes[j][2] == "p":
                    c[f"{way} lines"] += int(codes[j][3:])
                if i and seen[j][i - 1][0] != ".":
                    tally.classes[what, way, "before"] += 1
                    tally.classes[what, way, "kept"] += codes[j][1] == "k"
                    tally.classes[what, way, "knows"] += gone[j]
    return out


def times(where: Path) -> dict[tuple[str, Part, str], list[Time]]:
    out: dict[tuple[str, Part, str], list[Time]] = {}
    for name, kind, limit, stream, rate, *xs in lines(where / "times.tsv.xz"):
        vs = list(map(int, xs))
        out.setdefault((name, (kind, limit), rate), []).append(Time(stream, dict(zip(WAYS, vs[:4], strict=True)), dict(zip(WAYS, vs[4:], strict=True))))
    return out


def ratio(cases: list[Time], a: str, b: str) -> float:
    return sum(c.ns[a] for c in cases) / sum(c.ns[b] for c in cases)


def objects(cases: list[Time], a: str, b: str) -> float:
    return sum(c.objects[a] for c in cases) / sum(c.objects[b] for c in cases)


def at(xs: list[float], share: float) -> float:
    return sorted(xs)[int(share * (len(xs) - 1))]


def row(xs: list[float]) -> str:
    return " ".join(f"{x:.2f}" for x in xs)


def main() -> None:
    where = Path(sys.argv[1])
    tallies, clocks = follow(where), times(where)
    assert set(tallies) == set(clocks) == {(s, p, r) for s in SETS for p in PARTS for r in RATES}

    for part in PARTS:
        print(f"\n== {part[0]}, at most {part[1]} rows")
        for name in SETS:
            for rate in RATES:
                c = tallies[name, part, rate].moments
                print(f"  {name}, {rate}%: moments {c['moments']}, asked {c['asked']}, no solution known by any {c['known by any']} (" +
                      ", ".join(f"{k} {c[k]}" for k in ("names knows, how not", "how knows, names not", "names knows, both not")) + "); " + "; ".join(
                    f"{w} knows {c[f'{w} knows']}, runs {c[f'{w} runs']}" + (f", proves {c[f'{w} proves']} with {c[f'{w} lines'] / max(1, c[f'{w} proves']):.1f} lines, has none {c[f'{w} has none']}" if rate != "0" else "")
                    for w in WAYS))

    print("\n== kept without a run, of the moments before which there was no solution; and those after which it is known")
    for rate in RATES:
        for part in PARTS:
            total: Counter[tuple[str, str, str]] = Counter()
            for name in SETS:
                total += tallies[name, part, rate].classes
            for what in sorted({k[0] for k in total}):
                print(f"  {rate}%, {part[0]}, {part[1]}, {what}: " + "; ".join(
                    f"{w} {total[what, w, 'kept']} and {total[what, w, 'knows']} of {total[what, w, 'before']}" for w in WAYS))

    print(f"\n== time and small objects against fresh, for {', '.join(SETS)}")
    for part in PARTS:
        for rate in RATES:
            cs = [clocks[name, part, rate] for name in SETS]
            print(f"  {part[0]}, {part[1]}, {rate}%: fresh ms " + " ".join(f"{sum(c.ns['fresh'] for c in x) / 1e6:.1f}" for x in cs))
            for w in WAYS[1:]:
                print(f"    {w}: time {row([ratio(x, w, 'fresh') for x in cs])}; objects {row([objects(x, w, 'fresh') for x in cs])}")
            print(f"    how against names: time {row([ratio(x, 'how', 'names') for x in cs])}; objects {row([objects(x, 'how', 'names') for x in cs])}")

    print("\n== the streams by themselves, all sets: those where fresh takes 0.1 ms or more")
    tails: dict[tuple[Part, str, str], float] = {}
    for part in PARTS:
        for rate in RATES:
            all_ = [c for name in SETS for c in clocks[name, part, rate]]
            for w in WAYS[1:]:
                rs = [c.ns[w] / c.ns["fresh"] for c in all_ if c.ns["fresh"] >= 100_000]
                lost, won = max(all_, key=lambda c: c.ns[w] - c.ns["fresh"]), max(all_, key=lambda c: c.ns["fresh"] - c.ns[w])
                tails[part, rate, w] = at(rs, 0.95)
                print(f"  {part[0]}, {part[1]}, {rate}%, {w}: {len(rs)} streams, median {at(rs, 0.5):.2f}, 5th percentile {at(rs, 0.05):.2f}, 95th {at(rs, 0.95):.2f}, largest {max(rs):.2f}; "
                      f"slower {sum(c.ns[w] > c.ns['fresh'] for c in all_)} of {len(all_)}; most lost {(lost.ns[w] - lost.ns['fresh']) / 1e3:.0f} us, most won {(won.ns['fresh'] - won.ns[w]) / 1e3:.0f} us")

    print("\n== memory for each contradiction at the start, KB, and the numbers in what is kept")
    held: dict[tuple[str, str], list[int]] = {}
    for text in (where / "held.tsv").open():
        name, way, *xs = text.rstrip("\n").split("\t")
        held[name, way] = list(map(int, xs))
    most = 0.0
    for name in SETS:
        kb = {w: (held[name, w][1] - held[name, "nothing"][1]) / max(1, held[name, w][0]) / 1024 for w in WAYS[1:]}
        most = max(most, *kb.values())
        print(f"  {name}: {held[name, 'names'][0] // 100} contradictions, " + ", ".join(f"{w} {kb[w]:.2f} KB, {held[name, w][2] / max(1, held[name, w][0]):.0f} numbers" for w in WAYS[1:]))

    print("\n== rules, for " + ", ".join(p[0] for p in RULED) + " with at most 200 rows")

    def rule(name: str, limit: float, found: dict[str, float]) -> None:
        bad = {k: round(v, 3) for k, v in found.items() if v > limit}
        print(f"  {name}: {not bad}, largest {max(found.values()):.3f}" + (f", {len(bad)} of {len(found)} fail: {bad}" if bad else f" in {len(found)}"))

    def every(rate: str, a: str, b: str) -> dict[str, float]:
        return {f"{name} {part[0]}": ratio(clocks[name, part, rate], a, b) for part in RULED for name in SETS}

    rule("R1 names/fresh at 0%, 0.90", 0.90, every("0", "names", "fresh"))
    rule("R2 names/how at 0%, 0.95", 0.95, every("0", "names", "how"))
    rule("R3 how/names at 100%, 0.90", 0.90, every("100", "how", "names"))
    rule("R4 both/names at 0%, 1.02", 1.02, every("0", "both", "names"))
    ten = {k: max(v, every("10", "both", "how")[k]) for k, v in every("10", "both", "names").items()}
    rule("R4 both/the better one at 10%, 1.02", 1.02, ten)
    rule("R4 both/how at 100%, 1.05", 1.05, every("100", "both", "how"))
    rule("R5 95th percentile against fresh, 1.10", 1.10, {f"{w} {rate}% {part[0]}": tails[part, rate, w] for part in RULED for rate in RATES for w in WAYS[1:]})
    print(f"  R5 no stream loses 100 ms: {all(c.ns[w] - c.ns['fresh'] < 10**8 for cs in clocks.values() for c in cs for w in WAYS[1:])}")
    print(f"  R6 at most 10 KB: {most <= 10}, {most:.2f}")
    none = {w: sum(t.moments[f"{w} has none"] for t in tallies.values()) for w in WAYS}
    print(f"  R7 how and both leave no more requests without a derivation than names: {max(none['how'], none['both']) <= none['names']}, {none}")


if __name__ == "__main__":
    main()
