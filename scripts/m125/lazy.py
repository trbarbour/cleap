#!/usr/bin/env python3
"""Step M125: the output of `m125` against PROTOCOL.md: the checks, the work, the times, the memory and the rules.

    lazy.py DIR"""
import sys
from collections import Counter
from functools import cache
from itertools import groupby, product
from pathlib import Path

SETS = ("fresh", "unit", "sparse", "difference", "mixed", "later")
KINDS = ("edit", "grow")
MODES = ("never", "fourth", "every")
WAYS = ("again", "eager", "lazy")
CLASSES = ("add", "drop", "back", "coefficient", "weaker", "stronger", "factor", "same")
Row = tuple[tuple[int, ...], int]


def row(text: str) -> Row:
    cs, k = text.split(":")
    return tuple(map(int, cs.split(","))), int(k)


@cache
def solved(rows: tuple[Row, ...]) -> bool:
    n = len(rows[0][0])
    most = {3: 6, 4: 4, 5: 3}.get(n, 2)
    return any(all(sum(c * x for c, x in zip(cs, xs, strict=True)) + k <= 0 for cs, k in rows) for xs in product(range(most), repeat=n))


def after(rows: list[Row], how: str) -> list[Row]:
    match how.split("@"):
        case ["add", r]:
            return [*rows, row(r)]
        case ["drop", i]:
            return [r for j, r in enumerate(rows) if j != int(i)]
        case ["put", i, r]:
            return [row(r) if j == int(i) else q for j, q in enumerate(rows)]
    raise ValueError(how)


def numbers(text: str) -> list[int]:
    return [int(k) for k in text.split(",")] if text else []


def trace(where: Path, name: str, kind: str) -> dict[str, Counter[str]]:
    counts: dict[str, Counter[str]] = {c: Counter() for c in ("start", *CLASSES, "all")}
    with (where / f"{name}.{kind}").open() as given, (where / f"{name}.{kind}.trace").open() as out:
        moments = groupby((t.rstrip("\n").split("\t") for t in out), key=lambda f: f[0])
        for text, (key, group) in zip(given, moments, strict=True):
            own, _, start, *edits = text.rstrip("\n").split("\t")
            assert own == key
            rows = list(map(row, start.split(";")))
            for edit, (_, what, place, lazy, again, asked, ran, ran_eager, named, old, new) in zip(["", *edits], group, strict=True):
                if edit:
                    cls, how = edit.split("@", 1)
                    assert cls == what
                    rows = after(rows, how)
                places = numbers(new)
                gone = lazy != "quiet"
                assert gone == bool(places)
                if gone:
                    assert not solved(tuple(rows[k] for k in places)), key
                into = [counts[what], counts["all"]]
                for c in into:
                    c["moments"] += 1
                    c["no solution"] += gone
                    c["again finds it"] += again == "1"
                    c["not asked yet"] += lazy == "unasked"
                    c["lazy asks"] += asked == "1"
                    c["lazy runs"] += ran == "1"
                    c["eager asks"] += named == "1"
                    c["eager runs"] += ran_eager == "1"
                    if old and place:
                        used = int(place) in numbers(old)
                        u = "used" if used else "unused"
                        c[u] += 1
                        c[f"{u}, stays without a run"] += ran == "0"
                        c[f"{u}, names wanted"] += asked == "1"
    return counts


def main() -> None:
    where = Path(sys.argv[1])
    for kind in KINDS:
        total: dict[str, Counter[str]] = {}
        for name in SETS:
            counts = trace(where, name, kind)
            for k, c in counts.items():
                total[k] = total.get(k, Counter()) + c
            a = counts["all"]
            print(f"{kind}, {name}: " + ", ".join(f"{k} {a[k]}" for k in ("moments", "no solution", "again finds it", "lazy runs", "eager runs", "lazy asks", "eager asks")))
        print(f"\n{kind}, all sets:")
        for k, c in total.items():
            if c["moments"]:
                print(f"  {k}: " + ", ".join(f"{x} {v}" for x, v in c.items() if v))
        print()
    ratios: dict[tuple[str, str, str], list[float]] = {}
    for kind in KINDS:
        for mode in MODES:
            for name in SETS:
                ns, objects = [0, 0, 0], [0, 0, 0]
                worst = 0
                for t in (where / f"{name}.{kind}.times").open():
                    _, m, *xs = t.rstrip("\n").split("\t")
                    if m != mode:
                        continue
                    vs = list(map(int, xs))
                    ns = [a + b for a, b in zip(ns, vs[:3], strict=True)]
                    objects = [a + b for a, b in zip(objects, vs[3:], strict=True)]
                    worst = max(worst, vs[2] - vs[1])
                for against, i in (("eager", 1), ("again", 0)):
                    ratios.setdefault((kind, mode, against), []).append(ns[2] / ns[i])
                print(f"{kind}, explained {mode}, {name}: ms " + ", ".join(f"{w} {x / 1e6:.1f}" for w, x in zip(WAYS, ns, strict=True)) +
                      "; objects " + ", ".join(f"{w} {x}" for w, x in zip(WAYS, objects, strict=True)) + f"; largest loss of lazy against eager {worst / 1e3:.0f} us")
    print(f"\nlazy against the others, for {', '.join(SETS)}:")
    for (kind, mode, against), rs in ratios.items():
        print(f"  {kind}, explained {mode}, against {against}: " + ", ".join(f"{r:.2f}" for r in rs))
    print("\nmemory for each contradiction at the start, KB and numbers in rows:")
    most = 0.0
    for name in SETS:
        held = {f[0]: list(map(int, f[1:])) for f in (t.split("\t") for t in (where / f"{name}.held").open())}
        per = {w: ((held[w][1] - held["nothing"][1]) / held[w][0] / 1024, held[w][2] / held[w][0]) for w in ("lazy", "eager") if held[w][0]}
        most = max([most, *(p[0] for w, p in per.items() if w == "lazy")])
        print(f"  {name}: {held['lazy'][0]} states, " + ", ".join(f"{w} {kb:.1f} KB, {k:.0f} numbers" for w, (kb, k) in per.items()))
    print("\nrules:")
    print("  lazy instead of eager:", max(ratios["edit", "never", "eager"]) <= 0.95 and max(ratios["edit", "every", "eager"]) <= 1.02)
    print("  lazy instead of again:", {m: max(ratios["edit", m, "again"]) <= 0.90 for m in MODES})
    print("  memory acceptable:", most <= 10)


if __name__ == "__main__":
    main()
