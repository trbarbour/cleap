#!/usr/bin/env python3
"""Step M114: the output of `m114` against PROTOCOL.md: the checks, the counts, the times and the rules.

    kept.py DIR"""
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path

SETS = ("fresh", "unit", "sparse", "difference", "later", "long")
KEPT = ("parents", "whole", "small")
REPLIES = ("fresh", "nothing", *KEPT)
SHOWN = ("fresh", *KEPT)
CLASSES = ("bound", "weaker", "stronger", "drop", "new", "back", "order", "factor")
TOUCHING = ("bound", "weaker", "drop")
Row = tuple[tuple[int, ...], int]
Rows = tuple[Row, ...]
Times = dict[tuple[str, str], Counter[str]]
EDITS: dict[tuple[str, str], list[int]] = {}
LINES: Counter[str] = Counter()


@cache
def read(text: str) -> Rows:
    return tuple((tuple(map(int, cs.split(","))), int(k)) for cs, k in (row.split(":") for row in text.split(";")))


def norm(r: Row) -> Row:
    g = gcd(*r[0])
    return (tuple(c // g for c in r[0]), -(-r[1] // g)) if g else r


@cache
def covers(s: Row, r: Row) -> bool:
    """Whether step M105 accepts the row `s` for the kept name `r`: they are equal, or `s` can't hold, or `f * norm(s)` is at least `r` at each place, for some `f >= 0`."""
    if s == r or (min(s[0]) >= 0 and s[1] > 0):
        return True
    pairs = [*zip(norm(s)[0], r[0], strict=True), (norm(s)[1], r[1])]
    low = max([Fraction(0), *(Fraction(y, x) for x, y in pairs if x > 0)])
    high = [Fraction(y, x) for x, y in pairs if x < 0]
    return all(y <= 0 for x, y in pairs if x == 0) and all(low <= h for h in high)


@cache
def solved(text: str) -> bool:
    rows = read(text)
    n = len(rows[0][0])
    most = {3: 6, 4: 4, 5: 3}.get(n, 2)
    return any(all(sum(c * x for c, x in zip(cs, xs, strict=True)) + k <= 0 for cs, k in rows) for xs in product(range(most), repeat=n))


def show(where: Path, name: str) -> tuple[Times, Counter[str]]:
    size = len(REPLIES) + len(SHOWN) + 4
    ms: Times = {(w, a): Counter() for a, ws in (("reply", REPLIES), ("shown", SHOWN)) for w in ws}
    known: Counter[str] = Counter()
    count: Counter[str] = Counter()
    carried: dict[str, Counter[str]] = {c: Counter() for c in CLASSES}
    touched: dict[str, Counter[str]] = {f"{c}, {u}": Counter() for c in TOUCHING for u in ("a used row", "others only")}
    lost: dict[str, Counter[str]] = {"whole": Counter(), "small": Counter()}
    kept: Counter[str] = Counter()
    worst: Counter[str] = Counter()
    with (where / f"{name}.in").open() as streams, (where / f"{name}.out").open() as out:
        for text in streams:
            key, _, start, *changes = text.rstrip("\n").split("\t")
            moments = [("start", start), *((c, rows) for c, _, rows in (x.split("@") for x in changes))]
            seen: dict[tuple[str, str], list[str]] = {}
            nanos: dict[tuple[str, str], list[int]] = {}
            for _ in range(size):
                line = next(out).rstrip("\n").split("\t")
                assert line[0] == key
                seen[line[1], line[2]] = line[4].split("|")
                assert len(seen[line[1], line[2]]) == len(moments)
                if line[3]:
                    nanos[line[1], line[2]] = list(map(int, line[3].split(",")))
            for way, ts in nanos.items():
                EDITS.setdefault(way, []).extend(ts[1:])
                for (what, _), t in zip(moments, ts, strict=True):
                    ms[way][what] += t
            for w in KEPT:
                worst[w] = max(worst[w], sum(nanos[w, "reply"]) - sum(nanos["nothing", "reply"]))
            trace = {w: [m.split("/") for m in seen[w, "trace"]] for w in KEPT}
            count["streams"] += 1
            for at, (what, rows) in enumerate(moments):
                now = {w: seen[w, "reply"][at] for w in REPLIES}
                assert now["nothing"] == "gone" or now["nothing"] == seen["driver", "trace"][at], key
                assert now["nothing"] != "gone" or seen["driver", "trace"][at] == "gone" or what in ("new", "back"), key
                assert len({r for w, r in now.items() if w != "fresh" and r != "gone"}) <= 1, key
                count["moments"] += 1
                count["any"] += "gone" in now.values()
                for w, r in now.items():
                    known[w] += r == "gone"
                    count[f"{w} alone misses"] += r != "gone" and all(q == "gone" for v, q in now.items() if v not in (w, "nothing"))
                if "gone" in now.values():
                    assert not solved(rows), key
                for w in SHOWN:
                    s = seen[w, "shown"][at]
                    assert s.startswith("gone") == (now[w] == "gone"), key
                    count[f"{w} shows none"] += s == "gone 0"
                for w in KEPT:
                    how, note = trace[w][at][:2]
                    assert (how == "-") == (now[w] != "gone"), key
                    if how == "first":
                        count[f"{w} new"] += 1
                        kept[w] += sum(len(cs) + 1 for cs, _ in read(note)) if w == "parents" else int(note)
                if at and what not in ("new", "back") and all(trace[w][at - 1][0] != "-" for w in KEPT):
                    before = read(moments[at - 1][1])
                    names = read(trace["parents"][at - 1][1])
                    after = Counter(read(rows))
                    gone = [r for r in before if r not in after] if what != "drop" else [r for r, k in Counter(before).items() if k > after[r]]
                    into = [carried[what]]
                    if what in TOUCHING:
                        # The row for a name may have changed since it was named.
                        used = any(covers(s, r) for s in gone for r in names)
                        assert used or trace["parents"][at][0] == "kept", key
                        into.append(touched[f"{what}, {'a used row' if used else 'others only'}"])
                    for c in into:
                        c["moments"] += 1
                        for w in KEPT:
                            c[w] += trace[w][at][0] == "kept"
                        c["no solution by any"] += "gone" in now.values()
                if at and trace["whole"][at][0] == trace["small"][at][0] == "kept" and trace["whole"][at - 1][0] == trace["small"][at - 1][0] == "first":
                    LINES["both carried"] += 1
                    LINES["small has fewer lines"] += int(seen["small", "shown"][at].split()[1]) < int(seen["whole", "shown"][at].split()[1])
                if at:
                    why = {w: trace[w][at][2] for w in ("whole", "small")}
                    for w, x in why.items():
                        if x:
                            lost[w][x.split()[0]] += 1
                    # The same first evidence, rows found by both: the same verdict.
                    if trace["whole"][at - 1][0] == trace["small"][at - 1][0] == "first" and why["whole"] not in ("", "row"):
                        count["same verdict"] += why["whole"] == why["small"]
                        assert why["whole"] == why["small"], key
    print(f"\n== {name}: {count['streams']} streams, {count['moments']} moments, no solution by any way in {count['any']}")
    print("  known:", ", ".join(f"{w} {known[w]}" for w in REPLIES))
    print("  misses what all others know:", ", ".join(f"{w} {count[f'{w} alone misses']}" for w in ("fresh", *KEPT)))
    print("  carried, after evidence in all three:")
    for what, c in [*carried.items(), *touched.items()]:
        if c["moments"]:
            print(f"    {what}: {c['moments']} moments, " + ", ".join(f"{w} {c[w]}" for w in KEPT) + f", no solution by any {c['no solution by any']}")
    print("  the old derivation:", ", ".join(f"{w} {dict(sorted(c.items()))}" for w, c in lost.items()), f"; the same verdict where rows are found {count['same verdict']}")
    print("  numbers kept for new evidence:", ", ".join(f"{w} {kept[w]} for {count[f'{w} new']}" for w in KEPT))
    print("  no derivation shown:", ", ".join(f"{w} {count[f'{w} shows none']}" for w in SHOWN))
    for asked, ws in (("reply", REPLIES), ("shown", SHOWN)):
        print(f"  ms, {asked}:", ", ".join(f"{w} {ms[w, asked].total() / 1e6:.1f}" for w in ws))
        for what in ("start", *CLASSES):
            print(f"    {what}:", ", ".join(f"{w} {ms[w, asked][what] / 1e6:.1f}" for w in ws))
    print("  largest loss of a stream against nothing, µs:", ", ".join(f"{w} {worst[w] / 1e3:.0f}" for w in KEPT))
    return ms, known


def main() -> None:
    where = Path(sys.argv[1])
    found = {name: show(where, name) for name in SETS}

    def ratio(asked: str, a: str, b: str) -> list[float]:
        return [found[s][0][a, asked].total() / found[s][0][b, asked].total() for s in SETS]

    print(f"\ntimes, for {', '.join(SETS)}:")
    for asked, a, b in (("reply", "small", "whole"), ("reply", "parents", "small"), ("reply", "parents", "nothing"), ("reply", "small", "nothing"), ("reply", "parents", "fresh"),
                        ("reply", "small", "fresh"), ("shown", "small", "whole"), ("shown", "small", "parents"), ("shown", "small", "fresh"), ("shown", "parents", "fresh")):
        print(f"  {asked}, {a} against {b}: {', '.join(f'{x:.2f}' for x in ratio(asked, a, b))}")
    print("one edit in all sets, µs: median, 99 of 100 are below, largest")
    for (w, asked), ts in EDITS.items():
        xs = sorted(ts)
        print(f"  {asked}, {w}: {xs[len(xs) // 2] / 1e3:.1f}, {xs[len(xs) * 99 // 100] / 1e3:.1f}, {xs[-1] / 1e3:.0f}")
    print(f"unused lines: {dict(LINES)}")
    print("moments known, small against whole and parents against small:")
    for a, b in (("small", "whole"), ("parents", "small"), ("small", "fresh")):
        print(f"  {a} against {b}: {', '.join(f'{found[s][1][a] / found[s][1][b]:.3f}' for s in SETS)}")


if __name__ == "__main__":
    main()
