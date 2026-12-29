#!/usr/bin/env python3
"""Step M173: reads the records of `run.sh`, checks them, adds them up and says which rules of PROTOCOL.md hold.

    evidence.py DIR [DIR]    with a second run: whether everything but the times is the same, and how far the ratios are apart"""
import lzma
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from pathlib import Path
from typing import NamedTuple

OLD = ("fresh", "unit", "sparse", "difference", "mixed", "later", "held", "drawn", "coarse", "unseen")
NEW = "strange"
WAYS = ("fresh", "plain", "tidy", "direct", "look, fresh", "look, tidy", "m30", "bounded", "look, m30", "look, bounded", "sum", "look, sum", "look, both")
PAST = ("plain", "tidy", "direct", "look, tidy", "sum", "look, sum", "look, both")
CHOICE = ("look, tidy", "look, m30", "look, bounded", "look, sum", "look, both")
TRUTH = {"n": "no solution in fractions either", "f": "only in fractions", "s": "a solution"}
ENDS = {"!": "a contradiction", "c": "all out, nothing shows", "r": "a condition on remainders", "w": "the limit of rows"}
SAID = {"p": "derivation", "y": "point", "o": "a solution was seen", ".": "nothing", "s": "settled at 0", "f": "finished", "w": "limit of rows", "b": "step M53's limit", "c": "closed", "l": "a limit"}


class Moment(NamedTuple):
    set_: str
    truth: str
    end: str
    plain: tuple[int, int, int]
    tidy: tuple[int, int, int]
    said: dict[str, str]
    objects: dict[str, int]
    ns: dict[str, int]


def lines(path: Path) -> Iterator[list[str]]:
    with lzma.open(path, "rt") as f:
        for text in f:
            yield text.rstrip("\n").split("\t")


def tally(text: str) -> tuple[int, int, int]:
    a, b, c = map(int, text.split("/"))
    return a, b, c


def read(where: Path) -> list[Moment]:
    truth = {f"{stream}/{i}": letter for _, stream, letters in lines(where / "truth.tsv.xz") for i, letter in enumerate(letters)}
    out: list[Moment] = []
    k = len(WAYS)
    for t, c in zip(lines(where / "trace.tsv.xz"), lines(where / "times.tsv.xz"), strict=True):
        assert t[:2] == c[:2]
        m = Moment(t[0], truth[t[1]], t[2], tally(t[3]), tally(t[4]), dict(zip(WAYS, t[5:5 + k], strict=True)), dict(zip(WAYS, map(int, t[5 + k:]), strict=True)), dict(zip(WAYS, map(int, c[2:]), strict=True)))
        # `onward_none`, and the same for the finders: against Z3, or a checked solution.
        assert m.truth != "s" or not any(s.startswith("p") for s in m.said.values()), t[1]
        assert m.truth == "s" or not any(s in "yo" for s in m.said.values()), t[1]
        # `onward_keeps`.
        assert (m.end == "!") == m.said["fresh"].startswith("p")
        assert m.end != "!" or all(m.said[w].startswith("p") for w in ("plain", "tidy", "look, fresh", "look, tidy", "look, both")), t[1]
        out.append(m)
    return out


def ratio(ms: Iterable[Moment], a: str, b: str) -> float:
    ms = list(ms)
    return sum(m.ns[a] for m in ms) / sum(m.ns[b] for m in ms)


def at(xs: list[float], share: float) -> float:
    return sorted(xs)[int(share * (len(xs) - 1))]


def found(m: Moment, way: str) -> bool:
    return m.said[way].startswith("p")


def main() -> None:
    ms = read(Path(sys.argv[1]))
    old, new = [m for m in ms if m.set_ != NEW], [m for m in ms if m.set_ == NEW]
    for title, some in (("step M169's ten sets", old), (f"the set `{NEW}`, which no trial has seen", new)):
        print(f"\n== {title}: {len(some)} requests; how step M53 ends, and what each way says")
        for truth, name in TRUTH.items():
            of = [m for m in some if m.truth == truth]
            print(f"  {name}: {len(of)}")
            for end, how in ENDS.items():
                part = [m for m in of if m.end == end]
                if part:
                    print(f"    step M53 ends at {how}: {len(part)}")
                    for w in WAYS:
                        c = Counter(m.said[w][0] for m in part)
                        print(f"      {w}: " + ", ".join(f"{SAID[x]} {n}" for x, n in c.most_common()))
        candidates = [m for m in some if m.truth == "n" and m.end == "r"]
        print(f"  candidates, {len(candidates)}: found by `tidy` {sum(found(m, 'tidy') for m in candidates)}, by it and also by M30 {sum(found(m, 'tidy') and found(m, 'm30') for m in candidates)}, "
              f"also by the command's {sum(found(m, 'tidy') and found(m, 'bounded') for m in candidates)}, by it alone {sum(found(m, 'tidy') and not found(m, 'm30') and not found(m, 'bounded') for m in candidates)}, "
              f"by M30 and not by it {sum(found(m, 'm30') and not found(m, 'tidy') for m in candidates)}, by `plain` {sum(found(m, 'plain') for m in candidates)}")
        for w in ("plain", "tidy"):
            work: list[tuple[int, int, int]] = [m.plain if w == "plain" else m.tidy for m in some]
            went = [x for x in work if x[0]]
            print(f"  {w} after step M53: goes on in {len(went)}, links {sum(x[0] for x in went)}, rows made {sum(x[1] for x in went)}, left out {sum(x[2] for x in went)}")

        print("  time in us for a request, on average: " + ", ".join(WAYS))
        classes: list[tuple[str, Callable[[Moment], bool]]] = [("all", lambda m: True), ("with a solution", lambda m: m.truth == "s"), ("without", lambda m: m.truth != "s"),
                                                              ("  shown by step M53", lambda m: m.end == "!"), ("  candidates", lambda m: m.truth == "n" and m.end == "r"), ("  only in fractions", lambda m: m.truth == "f")]
        for name, belongs in classes:
            part = [m for m in some if belongs(m)]
            print(f"    {name}, {len(part)}: " + " ".join(f"{sum(m.ns[w] for m in part) / len(part) / 1e3:.1f}" for w in WAYS) + "; objects " + " ".join(f"{sum(m.objects[w] for m in part) / len(part):.0f}" for w in WAYS))
        print("  request by request, those with a solution, against step M53: median, 95th and 99th percentile, largest ratio; largest loss and gain in us")
        for w in WAYS[1:]:
            part = [m for m in some if m.truth == "s"]
            rs = [m.ns[w] / m.ns["fresh"] for m in part]
            print(f"    {w}: {at(rs, .5):.2f} {at(rs, .95):.2f} {at(rs, .99):.2f} {max(rs):.2f}; {max(m.ns[w] - m.ns['fresh'] for m in part) / 1e3:.0f} {max(m.ns['fresh'] - m.ns[w] for m in part) / 1e3:.0f}")
        print("  the same for all requests")
        for w in WAYS[1:]:
            rs = [m.ns[w] / m.ns["fresh"] for m in some]
            print(f"    {w}: {at(rs, .5):.2f} {at(rs, .95):.2f} {at(rs, .99):.2f} {max(rs):.2f}; {max(m.ns[w] - m.ns['fresh'] for m in some) / 1e3:.0f} {max(m.ns['fresh'] - m.ns[w] for m in some) / 1e3:.0f}")
        print("  derivations of the candidates: lines on average, at most, bits at most")
        for w in WAYS:
            ds = [tuple(map(int, m.said[w][1:].split("/"))) for m in candidates if found(m, w)]
            if ds:
                print(f"    {w}: {len(ds)}, {sum(d[0] for d in ds) / len(ds):.2f}, {max(d[0] for d in ds)}, {max(d[1] for d in ds)}")

    print("\n== each set: time with a solution, `tidy`/fresh, `look, tidy`/fresh, `look, tidy`/`look, fresh`; everything, `look, tidy`/`look, m30`")
    for name in (*OLD, NEW):
        part = [m for m in ms if m.set_ == name]
        able = [m for m in part if m.truth == "s"]
        print(f"  {name}: {len(able)} of {len(part)}: {ratio(able, 'tidy', 'fresh'):.2f} {ratio(able, 'look, tidy', 'fresh'):.2f} {ratio(able, 'look, tidy', 'look, fresh'):.2f}; {ratio(part, 'look, tidy', 'look, m30'):.2f}")

    print("\n== rules")
    for title, some in (("ten sets", old), (NEW, new)):
        candidates = [m for m in some if m.truth == "n" and m.end == "r"]
        able = [m for m in some if m.truth == "s"]
        none = [m for m in some if m.truth != "s"]
        for w in ("tidy", "look, tidy", "sum", "look, sum", "look, both"):
            n = sum(found(m, w) for m in candidates)
            print(f"  T1 {title}, {w}: at least half of the candidates: {2 * n >= len(candidates)}, {n} of {len(candidates)}")
            print(f"  T2 {title}, {w}: at most 1.10 of fresh where there is a solution: {ratio(able, w, 'fresh') <= 1.10}, {ratio(able, w, 'fresh'):.3f}")
        print(f"  T3 {title}: `look, tidy` at most 1.10 of `look, fresh` where there is a solution: {ratio(able, 'look, tidy', 'look, fresh') <= 1.10}, {ratio(able, 'look, tidy', 'look, fresh'):.3f}")
        print(f"  T4 {title}: no request loses 100 ms: {all(m.ns[w] - m.ns['fresh'] < 10**8 for m in some for w in PAST)}")
        bits = max(int(m.said[w].split("/")[1]) for m in some for w in PAST if found(m, w))
        print(f"  T5 {title}: at most 64 bits: {bits <= 64}, {bits}")
        a, b = (sum(found(m, w) for m in none) for w in ("look, tidy", "look, m30"))
        print(f"  T6 {title}: `look, tidy` finds at least 99% of what M30 finds: {100 * a >= 99 * b}, {a} and {b}; and takes at most as long as `look, m30` on everything: "
              f"{ratio(some, 'look, tidy', 'look, m30') <= 1}, {ratio(some, 'look, tidy', 'look, m30'):.3f}; without a solution {ratio(none, 'look, tidy', 'look, m30'):.3f}, with one {ratio(able, 'look, tidy', 'look, m30'):.3f}")

        print(f"  T8 {title}: a contradiction of step M53 that the way misses: { {w: sum(m.end == '!' and not found(m, w) for m in some) for w in (*CHOICE, 'sum')} }")
        times = {w: sum(m.ns[w] for m in some) / sum(m.ns["fresh"] for m in some) for w in CHOICE}
        able_to = [w for w in CHOICE if 2 * sum(found(m, w) for m in candidates) >= len(candidates) and ratio(able, w, "fresh") <= 1.10]
        print(f"  T7 {title}: time on everything against fresh: { {w: round(t, 3) for w, t in times.items()} }; those that meet T1 and T2: {able_to}; the fastest of them: {min(able_to, key=times.__getitem__, default=None)}")

    if len(sys.argv) > 2:
        other = read(Path(sys.argv[2]))
        print(f"\n  R0 the same answers, work and objects: {[m[:-1] for m in ms] == [m[:-1] for m in other]}")
        far = []
        for name in (*OLD, NEW):
            for truth in ("s", "nf"):
                x, y = ([m for m in run if m.set_ == name and m.truth in truth] for run in (ms, other))
                far += [(abs(ratio(x, a, b) - ratio(y, a, b)), a, b, name, truth) for a, b in (("tidy", "fresh"), ("look, tidy", "fresh"), ("look, tidy", "look, fresh"), ("look, tidy", "look, m30"))]
        far.sort(reverse=True)
        print(f"  R0 ratios within 0.05: {far[0][0] <= 0.05}, {sum(f[0] > 0.05 for f in far)} of {len(far)} are not; the largest: {far[:3]}")


if __name__ == "__main__":
    main()
