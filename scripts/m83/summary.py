#!/usr/bin/env python3
"""Step M83: checks the runs of `m83` without Lean, compares the limits, and counts sums and repeated work.

    summary.py DIR

Step M46's `summary.py` reads the runs, works out each derivation and puts each point into the rows."""
import sys
from collections import Counter
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m66"))
from cases import load  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

m46: Any = load("m46", "summary")

HELD = ("long2", "stretched2", "joined")
SETS = ("open", "m33", "m45", "parts", "scaled", "tens", "thousands", "long", "stretched", *HELD)
OPEN = "any+any"
TIMED = ("m63", OPEN, "64+64", "64+128", "128+128")
ONCE = ("32+32", "32+64", "32+128", "64+256", "64+any")
COUNTED = (OPEN, "64+64", "64+128", "128+128")


def why(x: Any) -> str:
    """The reason of a stop after a refused sum: `final`, `replay`, or the search's own."""
    return next(w for w in x.evidence.split()[1:] if "/" not in w)


class Half(NamedTuple):
    bounds: int
    sums: int
    cuts: int
    refused: int
    widest: int
    last: int | None
    again: int

    @property
    def made(self) -> int:
        return self.bounds + self.sums + self.cuts


def half(text: str) -> Half | None:
    if text == "-":
        return None
    b, s, c, r, w, last, again = text.split(",")
    return Half(int(b), int(s), int(c), int(r), int(w), None if last == "-" else int(last), int(again))


def counts(path: Path, asked: list[Any], bits: str) -> str:
    first = second = again = refused = replayed = derivations = over = 0
    lasts: list[int] = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, a, b, checked = text.rstrip("\n").split("\t")
        assert f"{name} {value}" == r.name
        halves = [h for h in (half(a), half(b)) if h]
        assert bits == "any" or all(h.widest <= int(bits) for h in halves), f"{name}: a sum over the limit was made"
        first += halves[0].made
        second += sum(h.made for h in halves[1:])
        again += sum(h.again for h in halves[1:])
        refused += sum(h.refused for h in halves)
        over += sum(h.widest > 64 for h in halves)
        lasts += [h.last for h in halves if h.last is not None]
        if checked != "-":
            derivations += 1
            replayed += int(checked)
    return (f"sums of the first half {first}, of the second {second}, {again} of them made before; refused {refused}; halves with a sum over 64 bits {over}; "
            f"last sums {len(lasts)}, bits: {m46.spread(lasts).rsplit(', all', 1)[0]}; made again by the check {replayed} in {derivations} derivations")


def main() -> None:
    where = Path(sys.argv[1])
    total: Counter[str] = Counter()
    lost: dict[str, Counter[str]] = {"held out": Counter(), "others": Counter()}
    answers: Counter[str] = Counter()
    for name in SETS:
        asked = m46.requests(where / f"{name}.in")
        runs = {way: m46.median_of(where, f"{name}.{way}", asked) for way in TIMED} | {way: m46.read(where / f"{name}.{way}.1", asked) for way in ONCE}
        base = runs[OPEN]
        group = "held out" if name in HELD else "others"
        answers[group] += sum(x.answered for x in base)
        print(f"\n== {name}: {len(asked)} requests, {dict(Counter(x.reply for x in base))}")
        for x, y, r in zip(runs["m63"], base, asked, strict=True):
            assert x._replace(micros=0) == y._replace(micros=0), f"{r.name}: without limits it isn't step M63's"
        for way, here in runs.items():
            for x, y, r in zip(base, here, asked, strict=True):
                assert {x.reply, y.reply} != {"excluded", "point"}, f"{r.name}: a contradiction"
                assert y.answered or y.evidence.startswith("wide") or x._replace(micros=0) == y._replace(micros=0), f"{r.name}: another stop without a refused sum"
            if way in ("m63", OPEN):
                continue
            gone = [(x, y, r) for x, y, r in zip(base, here, asked, strict=True) if x.answered and not y.answered]
            lost[group][way] += len(gone)
            print(f"  {way}: lost {len(gone)} {dict(Counter(x.reply for x, _, _ in gone))}, why {dict(Counter(why(y) for _, y, _ in gone))}, "
                  f"gained {sum(y.answered and not x.answered for x, y in zip(base, here, strict=True))}, "
                  f"stops after a refused sum {dict(Counter(why(y) for y in here if y.evidence.startswith('wide')))}, "
                  f"other evidence {sum(x.answered and y.answered and x.evidence != y.evidence for x, y in zip(base, here, strict=True))}", *[r.name.split()[0] for _, _, r in gone[:3]])
        # Proved as `final_more`: more room for the last sum alone loses no answer.
        for less, more in (("64+64", "64+128"), ("64+128", "64+256"), ("64+256", "64+any"), ("32+32", "32+64"), ("32+64", "32+128")):
            assert all(y.answered or not x.answered for x, y in zip(runs[less], runs[more], strict=True)), f"{name}: {more} loses against {less}"
        for way in TIMED:
            micros = [x.micros for x in runs[way]]
            total[way] += sum(micros)
            slower, faster = (sum(sign * (t - x.micros) > max(100, x.micros // 10) for t, x in zip(micros, base, strict=True)) for sign in (1, -1))
            print(f"  microseconds, {way}: {m46.spread(micros)}; against {OPEN} slower {slower}, faster {faster}")
        for way in COUNTED:
            print(f"  {way}: {counts(where / f'{name}.{way}.sums', asked, way.split('+')[0])}")
    print("\nall sets, microseconds:", {way: f"{t} ({100 * t / total[OPEN] - 100:+.1f}%)" for way, t in total.items()})
    for group, here in lost.items():
        print(f"lost, {group}, of {answers[group]} answers: {dict(here)}")


if __name__ == "__main__":
    main()
