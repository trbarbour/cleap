#!/usr/bin/env python3
"""Step M151: reads the records of a run of `run.sh`, checks them, adds them up and says which rules of PROTOCOL.md hold.

    evidence.py DIR"""
import lzma
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

SETS = ("fresh", "unit", "sparse", "difference", "mixed", "later", "held", "drawn")
RULED = (("turns", "200"), ("seeds", "200"), ("edit", "200"))
RISING = (("grow", "200"), ("rise", "200"))
PARTS = (*RULED, *RISING, ("turns", "20"), ("seeds", "20"))
RATES = ("0", "10", "100")
WAYS = ("fresh", "names", "how", "both", "regain", "shared", "late")
Part = tuple[str, str]
Where = tuple[str, Part, str]


class Time(NamedTuple):
    key: str
    ns: dict[str, int]
    objects: dict[str, int]


class Moment(NamedTuple):
    known: str
    ran: bool
    answer: str
    bits: tuple[int, int] | None
    carried: bool


class Grown(NamedTuple):
    """One derivation from the moment when it was made until it is gone: the bits of its largest number and of the names' at first, and the most later on."""
    first: tuple[int, int]
    most: tuple[int, int]
    moments: int


class Lost(NamedTuple):
    stream: str
    moment: int
    regained: bool
    derivation: bool


class Found(NamedTuple):
    tallies: dict[Where, Counter[str]]
    lost: dict[Where, list[Lost]]
    grown: dict[Where, list[Grown]]


def lines(path: Path) -> Iterator[list[str]]:
    with lzma.open(path, "rt") as f:
        for text in f:
            yield text.rstrip("\n").split("\t")


def moment(code: str) -> Moment:
    head, *bits = code.split("/")
    return Moment(head[0], head[1] == "r", head[2:], (int(bits[0]), int(bits[1])) if bits else None, bits[2:] == ["k"])


def spans(ms: list[Moment]) -> Iterator[Grown]:
    """A derivation ends where it isn't carried on, also if there is another one at once, by a run on all rows or on the named ones."""
    first = most = (0, 0)
    n = 0
    for m in [*ms, Moment(".", True, "", None, False)]:
        if n and not m.carried:
            yield Grown(first, most, n)
            n = 0
        if m.bits is not None:
            first, most = (first, (max(most[0], m.bits[0]), max(most[1], m.bits[1]))) if n else (m.bits, m.bits)
            n += 1


def follow(where: Path) -> Found:
    """What happened at each moment. The ways of a stream and a rate stand one after the other."""
    out = Found({}, {}, {})
    source = lines(where / "trace.tsv.xz")
    for head in source:
        group = [head, *(next(source) for _ in WAYS[1:])]
        name, kind, limit, stream, rate = head[:5]
        assert all(g[:5] == head[:5] and g[7] == head[7] and g[5] == way for g, way in zip(group, WAYS, strict=True)), stream
        key = (name, (kind, limit), rate)
        c = out.tallies.setdefault(key, Counter())
        lost = out.lost.setdefault(key, [])
        seen = {w: list(map(moment, g[6].split(" "))) for w, g in zip(WAYS, group, strict=True)}
        for i in range(len(seen["fresh"])):
            at = {w: seen[w][i] for w in WAYS}
            gone = {w: m.known != "." for w, m in at.items()}
            asked = at["fresh"].answer != "-"
            assert all((m.answer != "-") == asked for m in at.values()), stream
            # `State.finds`: nothing is missed that a new run finds.
            assert not gone["fresh"] or all(gone.values()), stream
            # `Known`: there is no derivation without names, or without the outcome that has them.
            assert all(at[w].known != "h" for w in ("regain", "shared", "late")), stream
            # `turn_forced`: as long as nobody asks, late and at once know the same.
            if rate == "0":
                assert gone["late"] == gone["regain"] and at["late"].ran == at["regain"].ran, stream
            c["moments"] += 1
            c["asked"] += asked
            c["known by any"] += any(gone.values())
            for w, m in at.items():
                c[f"{w} knows"] += gone[w]
                c[f"{w} runs"] += m.ran
                c[f"{w} proves"] += m.answer.startswith("p")
                c[f"{w} has none"] += m.answer == "x"
                c[f"{w} knows less than names"] += gone["names"] > gone[w]
                c[f"{w} knows less than how"] += gone["how"] > gone[w]
            c["shared knows less than regain"] += gone["regain"] > gone["shared"]
            c["regain knows less than shared"] += gone["shared"] > gone["regain"]
            if gone["names"] and not gone["both"]:
                lost.append(Lost(stream, i, gone["regain"], at["regain"].answer.startswith("p")))
        if rate == "100":
            out.grown.setdefault(key, []).extend(spans(seen["regain"]))
    return out


def times(where: Path) -> dict[Where, list[Time]]:
    out: dict[Where, list[Time]] = {}
    k = len(WAYS)
    for name, kind, limit, stream, rate, *xs in lines(where / "times.tsv.xz"):
        vs = list(map(int, xs))
        out.setdefault((name, (kind, limit), rate), []).append(Time(stream, dict(zip(WAYS, vs[:k], strict=True)), dict(zip(WAYS, vs[k:], strict=True))))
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
    found, clocks = follow(where), times(where)
    assert set(found.tallies) == set(clocks) == {(s, p, r) for s in SETS for p in PARTS for r in RATES}

    for part in PARTS:
        print(f"\n== {part[0]}, at most {part[1]} rows, all sets")
        for rate in RATES:
            c: Counter[str] = Counter()
            for name in SETS:
                c += found.tallies[name, part, rate]
            print(f"  {rate}%: moments {c['moments']}, asked {c['asked']}, no solution known by any {c['known by any']}")
            for w in WAYS:
                print(f"    {w}: knows {c[f'{w} knows']}, runs {c[f'{w} runs']}, less than names {c[f'{w} knows less than names']}, less than how {c[f'{w} knows less than how']}" +
                      (f", proves {c[f'{w} proves']}, has none {c[f'{w} has none']}" if rate != "0" else ""))

    print("\n== the moments where `both` has lost what `names` knows")
    for (name, part, rate), ms in found.lost.items():
        if ms:
            print(f"  {name}, {part[0]}, {part[1]}, {rate}%: {len(ms)}, regained {sum(m.regained for m in ms)}, with a derivation {sum(m.derivation for m in ms)}: " +
                  ", ".join(f"{m.stream} {m.moment}" for m in ms))

    print("\n== the derivations of `regain` at 100%: bits of the largest number, when made and at most later")
    for part in PARTS:
        gs = [g for name in SETS for g in found.grown[name, part, "100"]]
        growth = Counter(g.most[0] - g.first[0] for g in gs)
        print(f"  {part[0]}, {part[1]}: {len(gs)} derivations, {sum(g.moments > 1 for g in gs)} through an edit; when made at most {max(g.first[0] for g in gs)}, later at most {max(g.most[0] for g in gs)}; "
              f"names later at most {max(g.most[1] for g in gs)}; more bits: " + ", ".join(f"{k}: {v}" for k, v in sorted(growth.items())))

    print(f"\n== time and small objects against fresh, for {', '.join(SETS)}")
    for part in PARTS:
        for rate in RATES:
            cs = [clocks[name, part, rate] for name in SETS]
            print(f"  {part[0]}, {part[1]}, {rate}%: fresh ms " + " ".join(f"{sum(c.ns['fresh'] for c in x) / 1e6:.1f}" for x in cs))
            for w in WAYS[1:]:
                print(f"    {w}: time {row([ratio(x, w, 'fresh') for x in cs])}; objects {row([objects(x, w, 'fresh') for x in cs])}")
            for a, b in (("regain", "both"), ("shared", "regain"), ("late", "regain")):
                print(f"    {a} against {b}: time {row([ratio(x, a, b) for x in cs])}; objects {row([objects(x, a, b) for x in cs])}")

    print("\n== the streams by themselves, all sets: those where fresh takes 0.1 ms or more")
    tails: dict[tuple[Part, str, str], float] = {}
    for part in PARTS:
        for rate in RATES:
            every_one = [c for name in SETS for c in clocks[name, part, rate]]
            for w in WAYS[1:]:
                rs = [c.ns[w] / c.ns["fresh"] for c in every_one if c.ns["fresh"] >= 100_000]
                lost, won = max(c.ns[w] - c.ns["fresh"] for c in every_one), max(c.ns["fresh"] - c.ns[w] for c in every_one)
                tails[part, rate, w] = at(rs, 0.95)
                print(f"  {part[0]}, {part[1]}, {rate}%, {w}: {len(rs)} streams, median {at(rs, 0.5):.2f}, 5th percentile {at(rs, 0.05):.2f}, 95th {at(rs, 0.95):.2f}, largest {max(rs):.2f}; "
                      f"slower {sum(c.ns[w] > c.ns['fresh'] for c in every_one)} of {len(every_one)}; most lost {lost / 1e3:.0f} us, most won {won / 1e3:.0f} us")

    print("\n== memory for each contradiction at the start, KB: nobody has asked / someone has")
    held: dict[tuple[str, str, str], tuple[int, int]] = {}
    for text in (where / "held.tsv").open():
        name, way, asked_, gone_, size, _ = text.rstrip("\n").split("\t")
        held[name, way, asked_] = int(gone_), int(size)
    kb = {(name, w, a): (held[name, w, a][1] - held[name, "nothing", a][1]) / max(1, held[name, w, a][0]) / 1024 for name in SETS for w in WAYS[1:] for a in "01"}
    for w in WAYS[1:]:
        print(f"  {w}: " + ", ".join(f"{name} {kb[name, w, '0']:.2f}/{kb[name, w, '1']:.2f}" for name in SETS))

    print("\n== rules")

    def rule(name: str, limit: float, values: dict[str, float]) -> None:
        bad = {k: round(v, 3) for k, v in values.items() if v > limit}
        print(f"  {name}: {not bad}, largest {max(values.values()):.3f}" + (f", {len(bad)} of {len(values)} fail: {bad}" if bad else f" in {len(values)}"))

    def every(rate: str, a: str, b: str, parts: tuple[Part, ...] = RULED) -> dict[str, float]:
        return {f"{name} {part[0]}": ratio(clocks[name, part, rate], a, b) for part in parts for name in SETS}

    rule("R1 names/fresh at 0%, 0.90", 0.90, every("0", "names", "fresh"))
    rule("R2 names/how at 0%, 0.95", 0.95, every("0", "names", "how"))
    rule("R3 how/names at 100%, 0.90", 0.90, every("100", "how", "names"))
    for w in ("both", "regain", "shared"):
        rule(f"R4 {w}/names at 0%, 1.02", 1.02, every("0", w, "names"))
        rule(f"R4 {w}/the better one at 10%, 1.02", 1.02, {k: max(v, every("10", w, "how")[k]) for k, v in every("10", w, "names").items()})
        rule(f"R4 {w}/how at 100%, 1.05", 1.05, every("100", w, "how"))
    for w in WAYS[1:]:
        rule(f"R5 {w}, 95th percentile against fresh, 1.10", 1.10, {f"{rate}% {part[0]}": tails[part, rate, w] for part in RULED for rate in RATES})
    print(f"  R5 no stream loses 100 ms: {all(c.ns[w] - c.ns['fresh'] < 10**8 for cs in clocks.values() for c in cs for w in WAYS[1:])}")
    for w in WAYS[1:]:
        rule(f"R6 {w}, 10 KB", 10, {f"{name} {a}": kb[name, w, a] for name in SETS for a in "01"})
    none = {w: sum(t[f"{w} has none"] for t in found.tallies.values()) for w in WAYS}
    print(f"  R7 no more requests without a derivation than names: { {w: none[w] <= none['names'] for w in WAYS[2:]} }, {none}")
    less = {w: sum(t[f"{w} knows less than names"] + t[f"{w} knows less than how"] for t in found.tallies.values()) for w in WAYS[3:]}
    print(f"  N1 regain knows what names and how know: {less['regain'] == 0}, moments with less: {less}")
    for rate in RATES:
        rule(f"N2 regain/both at {rate}%, 1.02", 1.02, every(rate, "regain", "both"))
    rule("N3 shared/regain at 100%, 1.00", 1.00, every("100", "shared", "regain"))
    apart = {k: sum(t[k] for t in found.tallies.values()) for k in ("shared knows less than regain", "regain knows less than shared")}
    print(f"  N3 shared knows no less than regain, moment by moment: {apart['shared knows less than regain'] == 0}, {apart}")
    rule("N4 late/regain, only stronger, 0%, 0.95", 0.95, every("0", "late", "regain", RISING))
    for rate in ("10", "100"):
        rule(f"N4 late/regain, only stronger, {rate}%, 1.02", 1.02, every(rate, "late", "regain", RISING))
    most = max(g.most[0] for gs in found.grown.values() for g in gs)
    print(f"  N5 at most 64 bits in a derivation: {most <= 64}, {most}")


if __name__ == "__main__":
    main()
