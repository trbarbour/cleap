#!/usr/bin/env python3
"""Step M169: reads the records of a run of `run.sh`, checks them, adds them up and says which rules of PROTOCOL.md hold.

    evidence.py DIR"""
import lzma
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

from pack import unpack

BEFORE = ("fresh", "unit", "sparse", "difference", "mixed", "later", "held", "drawn")
SETS = (*BEFORE, "coarse", "unseen")
Part = tuple[str, str]
RULED: tuple[Part, ...] = (("turns", "200"), ("seeds", "200"), ("edit", "200"))
RISING: tuple[Part, ...] = (("adds", "200"), ("grow", "200"), ("rise", "200"))
RECAST: Part = ("recast", "200")
PARTS: tuple[Part, ...] = (*RULED, *RISING, RECAST, ("turns", "20"), ("seeds", "20"))
RATES = ("0", "10", "100")
PAIRS = (("shared", "kept"), ("kept", "shared"), ("shared", "early"), ("kept", "early"), ("early", "shared"), ("early", "kept"), ("shared", "spare"), ("kept", "spare"), ("early", "spare"), ("spare", "early"))
OLD = ("fresh", "names", "how", "both", "regain", "shared", "late")
M160 = ("kept", "rebuilt")
NEW = ("early", "spare")
WAYS = (*OLD, *M160, "once", *NEW)
PROVED = (*M160, "once", *NEW)
Where = tuple[str, Part, str]


class Time(NamedTuple):
    ns: dict[str, int]
    objects: dict[str, int]


class Moment(NamedTuple):
    known: str
    done: str
    answer: str
    support: int
    bits: int


class Held(NamedTuple):
    gone: int
    size: int


def lines(path: Path) -> Iterator[list[str]]:
    with lzma.open(path, "rt") as f:
        for text in f:
            yield text.rstrip("\n").split("\t")


def moment(code: str) -> Moment:
    head, support, bits = code.split("/")
    return Moment(head[0], head[1], head[2:], int(support), int(bits))


class Parting(NamedTuple):
    """Where one way still knows and the other doesn't: whether the set is one of step M160's, the kind of the stream, the class of the edit, what either had before."""
    old: bool
    kind: str
    edit: str
    before: str


def truths(where: Path) -> dict[tuple[str, str, str], str]:
    return {(name, kind, stream): said for name, kind, stream, said in lines(where / "truth.tsv.xz")}


def follow(where: Path, partings: dict[tuple[str, str], Counter[Parting]], moments: dict[tuple[str, str], Counter[Parting]], trace: str = "trace.tsv.xz") -> dict[Where, Counter[str]]:
    """What happened at each moment. The ways of a stream and a rate stand one after the other."""
    out: dict[Where, Counter[str]] = {}
    source = unpack(lines(where / trace))
    truth = truths(where)
    for head in source:
        group = [head, *(next(source) for _ in WAYS[1:])]
        name, kind, limit, stream, rate = head[:5]
        assert all(g[:5] == head[:5] and g[7] == head[7] and g[5] == way for g, way in zip(group, WAYS, strict=True)), stream
        c = out.setdefault((name, (kind, limit), rate), Counter())
        seen = {w: list(map(moment, g[6].split(" "))) for w, g in zip(WAYS, group, strict=True)}
        said = truth[name, kind, stream]
        edits = head[7].split(" ")
        for a, b in PAIRS:
            parted: Parting | None = None
            for i, (one, two) in enumerate(zip(seen[a], seen[b], strict=True)):
                if one.known != "." and two.known == ".":
                    if parted is None:
                        assert i > 0 and seen[a][i - 1].known != "." and seen[b][i - 1].known != ".", "the two part only at an edit, and both knew before"
                        parted = Parting(name != "unseen", kind, edits[i - 1], seen[a][i - 1].known + seen[b][i - 1].known)
                        partings.setdefault((a, b), Counter())[parted] += 1
                    moments.setdefault((a, b), Counter())[parted] += 1
                else:
                    parted = None
        for i in range(len(seen["fresh"])):
            at = {w: seen[w][i] for w in WAYS}
            gone = {w: m.known != "." for w, m in at.items()}
            asked = at["fresh"].answer != "-"
            assert all((m.answer != "-") == asked for m in at.values()), stream
            # `State.finds`: nothing is missed that a new run finds.
            assert not gone["fresh"] or all(gone.values()), stream
            # `always`: whoever asks and is told that there is no solution gets a derivation.
            assert all(at[w].answer != "x" for w in PROVED), stream
            # `State.sound`, against Z3 or a checked solution.
            assert said[i] == "u" or not any(gone.values()), stream
            # `turn_forced`: as long as nobody asks, late and at once know the same.
            if rate == "0":
                assert gone["late"] == gone["regain"] and at["late"].done == at["regain"].done, stream
            c["moments"] += 1
            c["asked"] += asked
            c["known by any"] += any(gone.values())
            c["none"] += said[i] == "u"
            for w, m in at.items():
                c[f"{w} knows"] += gone[w]
                c[f"{w} missed"] += said[i] == "u" and not gone[w]
                c[f"{w} asked and missed"] += asked and said[i] == "u" and not gone[w]
                c[f"{w} runs"] += m.done in "rt"
                c[f"{w} rescues"] += m.done in "st"
                c[f"{w} support"] += m.support
                c[f"{w} largest support"] = max(c[f"{w} largest support"], m.support)
                if m.answer.startswith("p"):
                    c[f"{w} proves"] += 1
                    c[f"{w} lines"] += int(m.answer[1:])
                    c[f"{w} most lines"] = max(c[f"{w} most lines"], int(m.answer[1:]))
                    c[f"{w} most bits"] = max(c[f"{w} most bits"], m.bits)
                c[f"{w} has none"] += m.answer == "x"
                for o in ("names", "how", "regain", "shared", "kept", "rebuilt", "early", "spare"):
                    c[f"{w} knows less than {o}"] += gone[o] > gone[w]
            if at["shared"].answer == "x":
                c["none, but a new run has one"] += at["fresh"].answer.startswith("p")
                c["none, and a new run shows it without one"] += at["fresh"].answer == "x"
                c["none, and a new run shows nothing"] += not gone["fresh"]
                c["none, and kept has one"] += at["kept"].answer.startswith("p")
                c["none, and early has one"] += at["early"].answer.startswith("p")
                c["none, and rebuilt has one"] += at["rebuilt"].answer.startswith("p")
    return out


def times(where: Path) -> dict[Where, list[Time]]:
    out: dict[Where, list[Time]] = {}
    k = len(WAYS)
    for name, kind, limit, _, rate, *xs in lines(where / "times.tsv.xz"):
        vs = list(map(int, xs))
        out.setdefault((name, (kind, limit), rate), []).append(Time(dict(zip(WAYS, vs[:k], strict=True)), dict(zip(WAYS, vs[k:], strict=True))))
    return out


def ratio(cases: list[Time], a: str, b: str) -> float:
    return sum(c.ns[a] for c in cases) / sum(c.ns[b] for c in cases)


def objects(cases: list[Time], a: str, b: str) -> float:
    return sum(c.objects[a] for c in cases) / sum(c.objects[b] for c in cases)


def at(xs: list[float], share: float) -> float:
    return sorted(xs)[int(share * (len(xs) - 1))]


def row(xs: list[float]) -> str:
    return " ".join(f"{x:.2f}" for x in xs)


def total(found: dict[Where, Counter[str]], part: Part, rate: str, sets: tuple[str, ...]) -> Counter[str]:
    c: Counter[str] = Counter()
    for name in sets:
        for k, v in found[name, part, rate].items():
            c[k] = max(c[k], v) if " most " in k or "largest" in k else c[k] + v
    return c


def main() -> None:
    where = Path(sys.argv[1])
    partings: dict[tuple[str, str], Counter[Parting]] = {}
    moments: dict[tuple[str, str], Counter[Parting]] = {}
    found, clocks = follow(where, partings, moments), times(where)
    assert set(found) == set(clocks) == {(s, p, r) for s in SETS for p in PARTS for r in RATES}

    for old, some in ((True, SETS[:-1]), (False, SETS[-1:])):
        print("\n== " + ("step M160's sets" if old else "the set that no trial has seen") + ", all kinds and rates: missed answers, and requests without a derivation")
        for rate in RATES:
            c: Counter[str] = Counter()
            for part in PARTS:
                c.update(total(found, part, rate, some))
            print(f"  {rate}%: moments {c['moments']}, no solution {c['none']}, known by any {c['known by any']}. Missed: " + ", ".join(f"{w} {c[f'{w} missed']}" for w in WAYS) +
                  ("" if rate == "0" else ". Asked, known and without a derivation: " + ", ".join(f"{w} {c[f'{w} has none']}" for w in WAYS)))

    print("\n== where two ways part: which one still knows and which one doesn't, by the edit at which they part")
    for a, b in PAIRS:
        n, m = partings.get((a, b), Counter()), moments.get((a, b), Counter())
        print(f"  {a} and not {b}: {sum(m.values())} moments, {sum(n.values())} places. In step M160's sets: {sum(k for p, k in m.items() if p.old)} moments, {sum(k for p, k in n.items() if p.old)} places")
        for p, k in sorted(m.items(), key=lambda x: -x[1]):
            print(f"    {k} moments, {n[p]} places: {"step M160's sets" if p.old else "unseen"}, {p.kind}, {p.edit}, before {p.before}")

    for part in PARTS:
        print(f"\n== {part[0]}, at most {part[1]} rows, all sets")
        for rate in RATES:
            c = total(found, part, rate, SETS)
            print(f"  {rate}%: moments {c['moments']}, asked {c['asked']}, no solution known by any {c['known by any']}")
            for w in WAYS:
                print(f"    {w}: knows {c[f'{w} knows']}, missed {c[f'{w} missed']}, runs {c[f'{w} runs']}, rescues {c[f'{w} rescues']}, support {c[f'{w} support'] / max(1, c[f'{w} knows']):.2f} rows, at most {c[f'{w} largest support']}" + (
                    f"; proves {c[f'{w} proves']}, has none {c[f'{w} has none']}, lines {c[f'{w} lines'] / max(1, c[f'{w} proves']):.2f}, at most {c[f'{w} most lines']}, bits at most {c[f'{w} most bits']}" if rate != "0" else ""))

    print("\n== where `shared` knows that there is no solution and has no derivation")
    groups: tuple[tuple[str, tuple[str, ...], tuple[Part, ...]], ...] = (("step M151's: turns, seeds, edit, its sets, 100%", BEFORE, RULED), ("everything, 10% and 100%", SETS, PARTS))
    for title, sets, parts in groups:
        for rate in ("100",) if parts == RULED else ("10", "100"):
            c = Counter()
            for part in parts:
                c.update(total(found, part, rate, sets))
            print(f"  {title}, {rate}: {c['shared has none']}. A new run shows it beside a condition on remainders: {c['none, and a new run shows it without one']}. A new run has another derivation: {c['none, but a new run has one']}. A new run shows nothing: {c['none, and a new run shows nothing']}. "
                  f"kept has one: {c['none, and kept has one']}, early has one: {c['none, and early has one']}, rebuilt has one: {c['none, and rebuilt has one']}")

    print("\n== time and small objects against fresh, and against shared: " + ", ".join(SETS))
    for part in PARTS:
        for rate in RATES:
            cs = [clocks[name, part, rate] for name in SETS]
            print(f"  {part[0]}, {part[1]}, {rate}%: fresh ms " + " ".join(f"{sum(c.ns['fresh'] for c in x) / 1e6:.1f}" for x in cs) + "; all together " +
                  ", ".join(f"{w} {ratio([c for x in cs for c in x], w, 'fresh'):.3f}" for w in WAYS[1:]))
            for w in WAYS[1:]:
                print(f"    {w}: time {row([ratio(x, w, 'fresh') for x in cs])}; objects {row([objects(x, w, 'fresh') for x in cs])}")
            for a, b in (("kept", "shared"), ("rebuilt", "shared"), ("rebuilt", "kept"), ("late", "shared"), ("early", "kept"), ("spare", "kept"), ("early", "shared"), ("early", "spare"), ("once", "fresh")):
                print(f"    {a} against {b}: time {row([ratio(x, a, b) for x in cs])}; objects {row([objects(x, a, b) for x in cs])}")

    print("\n== the streams by themselves, all sets: those where fresh takes 0.1 ms or more")
    tails: dict[tuple[Part, str, str], float] = {}
    for part in PARTS:
        for rate in RATES:
            each = [c for name in SETS for c in clocks[name, part, rate]]
            for w in WAYS[1:]:
                rs = [c.ns[w] / c.ns["fresh"] for c in each if c.ns["fresh"] >= 100_000]
                tails[part, rate, w] = at(rs, 0.95)
                print(f"  {part[0]}, {part[1]}, {rate}%, {w}: {len(rs)} streams, median {at(rs, 0.5):.2f}, 5th percentile {at(rs, 0.05):.2f}, 95th {at(rs, 0.95):.2f}, largest {max(rs):.2f}; "
                      f"most lost {max(c.ns[w] - c.ns['fresh'] for c in each) / 1e3:.0f} us, most won {max(c.ns['fresh'] - c.ns[w] for c in each) / 1e3:.0f} us")

    held: dict[tuple[str, str, str, str, str], Held] = {}
    for text in (where / "held.tsv").open():
        name, kind, way, asked_, edits, gone_, size, _ = text.rstrip("\n").split("\t")
        held[name, kind, way, asked_, edits] = Held(int(gone_), int(size))

    def kb(name: str, kind: str, w: str, a: str, edits: str) -> float:
        h = held[name, kind, w, a, edits]
        return (h.size - held[name, kind, "nothing", a, edits].size) / max(1, h.gone) / 1024

    print("\n== memory for each contradiction, KB: nobody has asked / someone has")
    for w in WAYS[1:]:
        print(f"  {w}, at the start: " + ", ".join(f"{name} {kb(name, 'turns', w, '0', '0'):.2f}/{kb(name, 'turns', w, '1', '0'):.2f}" for name in SETS))
    for w in ("shared", "late", *M160, *NEW):
        for edits in ("8", "16"):
            print(f"  {w}, after {edits} of `edit`: " + ", ".join(f"{name} {kb(name, 'edit', w, '0', edits):.2f}/{kb(name, 'edit', w, '1', edits):.2f}" for name in SETS))

    print("\n== rules")

    def rule(name: str, limit: float, values: dict[str, float]) -> None:
        bad = {k: round(v, 3) for k, v in values.items() if v > limit}
        print(f"  {name}: {not bad}, largest {max(values.values()):.3f}" + (f", {len(bad)} of {len(values)} fail: {bad}" if bad else f" in {len(values)}"))

    def every(rate: str, a: str, b: str, parts: tuple[Part, ...] = RULED) -> dict[str, float]:
        return {f"{name} {part[0]}": ratio(clocks[name, part, rate], a, b) for part in parts for name in SETS}

    def sums(key: str) -> int:
        return sum(t[key] for t in found.values())

    rule("R1 names/fresh at 0%, 0.90", 0.90, every("0", "names", "fresh"))
    rule("R2 names/how at 0%, 0.95", 0.95, every("0", "names", "how"))
    rule("R3 how/names at 100%, 0.90", 0.90, every("100", "how", "names"))
    for w in ("both", "regain", "shared", *M160, *NEW):
        rule(f"R4 {w}/names at 0%, 1.02", 1.02, every("0", w, "names"))
        rule(f"R4 {w}/the better one at 10%, 1.02", 1.02, {k: max(v, every("10", w, "how")[k]) for k, v in every("10", w, "names").items()})
        rule(f"R4 {w}/how at 100%, 1.05", 1.05, every("100", w, "how"))
    for w in WAYS[1:]:
        rule(f"R5 {w}, 95th percentile against fresh, 1.10", 1.10, {f"{rate}% {part[0]}": tails[part, rate, w] for part in RULED for rate in RATES})
    print(f"  R5 no stream loses 100 ms: {all(c.ns[w] - c.ns['fresh'] < 10**8 for cs in clocks.values() for c in cs for w in WAYS[1:])}")
    for w in WAYS[1:]:
        rule(f"R6 {w}, 10 KB at the start", 10, {f"{name} {a}": kb(name, "turns", w, a, "0") for name in SETS for a in "01"})
    none = {w: sums(f"{w} has none") for w in WAYS}
    print(f"  R7 no more requests without a derivation than names: { {w: none[w] <= none['names'] for w in WAYS[2:]} }, {none}")
    for w in ("regain", *M160, *NEW):
        less = {o: sums(f"{w} knows less than {o}") for o in ("names", "how")}
        print(f"  N1 {w} knows what names and how know: {not any(less.values())}, moments with less: {less}")
        for rate in RATES:
            rule(f"N2 {w}/both at {rate}%, 1.02", 1.02, every(rate, w, "both"))
    rule("N3 shared/regain at 100%, 1.00", 1.00, every("100", "shared", "regain"))
    print(f"  N3 shared knows no less than regain: {sums('shared knows less than regain') == 0}, {sums('shared knows less than regain')}")
    print(f"  K1 each request about a known contradiction has a derivation: {not any(none[w] for w in PROVED)}")
    for w in (*M160, *NEW):
        print(f"  K2 {w} knows no less than shared: {sums(f'{w} knows less than shared') == 0}, less {sums(f'{w} knows less than shared')}, more {sums(f'shared knows less than {w}')}")
        for rate in RATES:
            rule(f"K3 {w}/shared at {rate}%, 1.02", 1.02, every(rate, w, "shared"))
    rule("K4 kept/rebuilt at 10%, 1.02", 1.02, every("10", "kept", "rebuilt"))
    rule("K4 kept/rebuilt at 100%, 0.95", 0.95, every("100", "kept", "rebuilt"))
    for w in (*M160, *NEW):
        rule(f"K5 {w}/shared, memory after 8 and 16 edits, 1.10", 1.10, {f"{name} {a} {n}": kb(name, "edit", w, a, n) / kb(name, "edit", "shared", a, n) for name in SETS for a in "01" for n in ("8", "16")})
    print(f"  K6 at most 64 bits in a derivation that is shown: {max(t[f'{w} most bits'] for t in found.values() for w in (*M160, *NEW)) <= 64}, " +
          f"{ {w: max(t[f'{w} most bits'] for t in found.values()) for w in WAYS} }")
    for part in RISING:
        rule(f"K7 late/shared, {part[0]}, 0%, 0.95", 0.95, every("0", "late", "shared", (part,)))

    for w in NEW:
        less = {o: sums(f"{w} knows less than {o}") for o in ("shared", "kept")}
        print(f"  Q1 {w} knows no less than shared and kept: {not any(less.values())}, {less}")
        for rate in RATES:
            missed = {o: sum(t[f"{o} missed"] for (_, _, r), t in found.items() if r == rate) for o in (w, "kept")}
            print(f"  Q2 {w} misses at most half of what kept misses, {rate}%: {2 * missed[w] <= missed['kept']}, {missed}")
            unseen = {o: sum(t[f"{o} missed"] for (s, _, r), t in found.items() if r == rate and s == "unseen") for o in (w, "kept")}
            print(f"    in the unseen set: {2 * unseen[w] <= unseen['kept']}, {unseen}")
        for rate in RATES:
            rule(f"Q3 {w}/kept at {rate}%, 1.02", 1.02, every(rate, w, "kept"))
            rule(f"Q3 {w}/kept at {rate}%, recast, 1.02", 1.02, every(rate, w, "kept", (RECAST,)))
        rule(f"Q4 {w}/kept, memory after 8 and 16 edits, 1.10", 1.10, {f"{name} {a} {n}": kb(name, "edit", w, a, n) / kb(name, "edit", "kept", a, n) for name in SETS for a in "01" for n in ("8", "16")})
        rule(f"Q5 {w}, 95th percentile against fresh, recast, 1.10", 1.10, {rate: tails[RECAST, rate, w] for rate in RATES})
    for rate in RATES:
        rule(f"Q6 once/fresh at {rate}%, 1.02", 1.02, every(rate, "once", "fresh"))
    print(f"  Q6 once has a derivation for each contradiction that fresh shows: {none['once'] == 0}, fresh has none for {none['fresh']}")
    for rate in RATES:
        both = [c for part in PARTS for name in SETS for c in clocks[name, part, rate]]
        print(f"  Q7 early/spare at {rate}%, everything together: {ratio(both, 'early', 'spare'):.4f}")


if __name__ == "__main__":
    main()
