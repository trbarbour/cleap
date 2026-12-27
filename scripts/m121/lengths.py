#!/usr/bin/env python3
"""Step M121: works every derivation of the corpus out again, without Lean, and measures it as PROTOCOL.md says.

    lengths.py DIR

DIR has scan.tsv, apps.in, usual.tsv, wide.tsv and written.tsv from `run.sh`, step M88's files in DIR/m88, and step M23's and M30's requests in DIR/known.in. It writes DIR/corpus.tsv, the derivations of the applications, and the ones
without padding in three parts for Replay.lean."""

import sys
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
Row = tuple[tuple[int, ...], int]
Source = tuple[str, int]


@dataclass(frozen=True)
class Line:
    divisor: int
    """0 for a sum."""
    parts: tuple[tuple[int, Source], ...]
    says: Row


@dataclass(frozen=True)
class Derivation:
    lines: tuple[Line, ...]
    last: Source


@dataclass(frozen=True)
class Item:
    part: str
    name: str
    unknowns: int
    rows: tuple[Row, ...]
    proof: Derivation


def row(text: str) -> Row:
    cs, k = text.split(":")
    return tuple(map(int, cs.split(","))) if cs else (), int(k)


def source(text: str) -> Source:
    return text[0], int(text[1:])


def line(text: str) -> Line:
    how, says = text.split("=")
    if how.startswith("/"):
        cut = next(i for i, c in enumerate(how) if c in "rlu")
        return Line(int(how[1:cut]), ((1, source(how[cut:])),), row(says))
    parts = []
    for p in how.split("+") if how else []:
        cut = next(i for i, c in enumerate(p) if c in "rlu")
        parts.append((int(p[:cut]), source(p[cut:])))
    return Line(0, tuple(parts), row(says))


def derivation(text: str) -> Derivation:
    *lines, last = text.split(";")
    assert last.startswith("!")
    return Derivation(tuple(map(line, lines)), source(last[1:]))


def look(n: int, rows: tuple[Row, ...], known: list[Row], s: Source) -> Row:
    kind, i = s
    if kind == "u":
        assert i < n
        return tuple(-int(j == i) for j in range(n)), 0
    found = (rows if kind == "r" else known)[i]
    assert len(found[0]) == n
    return found


def derive(n: int, rows: tuple[Row, ...], known: list[Row], one: Line) -> Row:
    if one.divisor:
        cs, k = look(n, rows, known, one.parts[0][1])
        assert all(c % one.divisor == 0 for c in cs)
        return tuple(c // one.divisor for c in cs), -(-k // one.divisor)
    cs, k = (0,) * n, 0
    for m, s in one.parts:
        assert m >= 0
        ds, h = look(n, rows, known, s)
        cs, k = tuple(c + m * d for c, d in zip(cs, ds, strict=True)), k + m * h
    return cs, k


def clash(r: Row) -> bool:
    return all(c >= 0 for c in r[0]) and r[1] > 0


def accepted(x: Item) -> bool:
    known: list[Row] = []
    for one in x.proof.lines:
        if derive(x.unknowns, x.rows, known, one) != one.says:
            return False
        known.append(one.says)
    return clash(look(x.unknowns, x.rows, known, x.proof.last))


def references_to(d: Derivation) -> Iterator[tuple[int, Source]]:
    """The references to lines, each with the place that it is made from. The end's place is behind the last line."""
    for i, one in enumerate(d.lines):
        yield from ((i, s) for _, s in one.parts if s[0] == "l")
    if d.last[0] == "l":
        yield len(d.lines), d.last


def without(x: Item, gone: int) -> Item:
    """The same derivation without the rounding of the line `gone`: whoever used it uses its parent, and everything else is multiplied to match."""
    now: list[tuple[Source, int]] = []  # For each old line: where it is, and the factor by which it is too large.
    lines: list[Line] = []
    known: list[Row] = []

    def place(s: Source) -> tuple[Source, int]:
        return now[s[1]] if s[0] == "l" else (s, 1)

    for i, one in enumerate(x.proof.lines):
        parts = [(m, *place(s)) for m, s in one.parts]
        if one.divisor:
            _, s, w = parts[0]
            if i == gone:
                now.append((s, w * one.divisor))
                continue
            new = Line(one.divisor * w, ((1, s),), one.says)
            factor = 1
        else:
            factor = lcm(*(w for _, _, w in parts))
            new = Line(0, tuple((m * factor // w, s) for m, s, w in parts), one.says)
        says = derive(x.unknowns, x.rows, known, new)
        known.append(says)
        lines.append(Line(new.divisor, new.parts, says))
        now.append((("l", len(lines) - 1), factor))
    return Item(x.part, x.name, x.unknowns, x.rows, Derivation(tuple(lines), place(x.proof.last)[0]))


def padding(x: Item) -> list[str]:
    """What could go: unused lines, rows derived twice, and roundings without which there is still a contradiction."""
    lines = x.proof.lines
    used = {s[1] for _, s in references_to(x.proof)}
    found = [f"line {i} is unused" for i in range(len(lines)) if i not in used]
    found += [f"{n} lines say the same" for n in Counter(one.says for one in lines).values() if n > 1]
    return found + [f"the rounding of line {i} isn't needed" for i, one in enumerate(lines) if one.divisor and accepted(without(x, i))]


def reduced(x: Item) -> Item:
    """Roundings left out from the end on, as long as there is a contradiction. No single one of the others can go."""
    for i in reversed(range(len(x.proof.lines))):
        if x.proof.lines[i].divisor and accepted(y := without(x, i)):
            x = y
    return x


def show(d: Derivation) -> str:
    def says(r: Row) -> str:
        return f"{','.join(map(str, r[0]))}:{r[1]}"

    def how(one: Line) -> str:
        return f"/{one.divisor}{one.parts[0][1][0]}{one.parts[0][1][1]}" if one.divisor else "+".join(f"{m}{s[0]}{s[1]}" for m, s in one.parts)

    return ";".join([f"{how(one)}={says(one.says)}" for one in d.lines] + [f"!{d.last[0]}{d.last[1]}"])


def table(path: Path) -> Iterator[list[str]]:
    for text in path.read_text().splitlines():
        if text and not text.startswith("#"):
            yield text.split("\t")


def requests(path: Path) -> dict[tuple[str, str], tuple[int, tuple[Row, ...]]]:
    return {(name, value): (int(n), tuple(map(row, rows.split(";")))) for name, value, n, rows in table(path)}


def valued(n: int, rows: tuple[Row, ...], value: str) -> tuple[Row, ...]:
    """The guards, then the innermost unknown at most and at least the value."""
    if value == "any":
        return rows
    one = tuple(int(j == 0) for j in range(n))
    return (*rows, (one, -int(value)), (tuple(-c for c in one), int(value)))


def corpus(out: Path) -> Iterator[Item]:
    seen: set[tuple[str, str]] = set()
    for _, name, said, count, rows, proof in table(out / "scan.tsv"):
        if said == "accepted" and (rows, proof) not in seen:
            seen.add((rows, proof))
            yield Item("landed", name, int(count), tuple(map(row, rows.split(";"))), derivation(proof))
    known = requests(out / "known.in")
    for name, value, _, proof in table(HERE / "../m23/derivations.tsv"):
        n, rows_ = known[name, value]
        yield Item("m23", f"{name} {value}", n, valued(n, rows_, value), derivation(proof))
    for name, value, reply, _, _, _, proof in table(HERE / "../m30/found.tsv"):
        if reply == "excluded":
            n, rows_ = known[name, value]
            yield Item("m30", f"{name} {value}", n, valued(n, rows_, value), derivation(proof))
    for file, stem in (("known", "known"), ("fresh", "fresh"), ("wide", "wide"), ("m45", "m45"), ("thousands", "thousands"), ("doubled1000", "doubled")):
        asked = requests(out / "m88" / f"{stem}.in")
        for name, reply, *rest in table(out / "m88" / f"{file}.1"):
            if reply == "case":
                n, rows_ = asked[name, "any"]
                yield Item("m88 doubled" if stem == "doubled" else "m88", f"{file} {name}", n, rows_, derivation(rest[-1]))
    apps = requests(out / "apps.in")
    for name, _, _, reply, proof in table(out / "wide.tsv"):
        if reply == "excluded":
            yield Item(name.split("-")[0], name, *apps[name, "any"], derivation(proof))
    for name, proof in table(out / "written.tsv"):
        yield Item("exams, written", f"{name}-written", *apps[name, "any"], derivation(proof))


def at(xs: list[int], part: float) -> int:
    ys = sorted(xs)
    return ys[min(len(ys) - 1, int(part * len(ys)))]


def spread(xs: list[int]) -> str:
    return f"{at(xs, 0.5)}, {at(xs, 0.9)}, {at(xs, 0.99)}, {max(xs)}" if xs else "none"


def references(d: Derivation) -> Iterator[tuple[int, int]]:
    """For each reference to a line: how many lines back, and which line."""
    return ((i - s[1], s[1]) for i, s in references_to(d))


def shorter(x: Item) -> list[Item]:
    """An application's derivation, and without the roundings that aren't needed if there are any."""
    y = reduced(x)
    if y == x:
        return [x]
    assert accepted(y) and not padding(y), x.name
    return [x, Item(y.part, f"{y.name}-reduced", y.unknowns, y.rows, y.proof)]


def main() -> int:
    out = Path(sys.argv[1])
    groups: dict[str, list[Item]] = {}
    for x in corpus(out):
        assert accepted(x), f"{x.part} {x.name} isn't accepted"
        groups.setdefault(x.part, []).append(x)
    print("Every derivation accepted again.\nMedian, 90th and 99th percentile, most.\n")
    print("| Part | Derivations | Lines | Lines back | Lines from the start | Used twice or more | Unused lines |\n| --- | --: | --- | --- | --- | --- | --: |")
    for part, xs in groups.items():
        back = [b for x in xs for b, _ in references(x.proof)]
        front = [f for x in xs for _, f in references(x.proof)]
        uses = [Counter(f for _, f in references(x.proof)) for x in xs]
        shared = [sum(n > 1 for n in u.values()) for u in uses]
        unused = sum(len(x.proof.lines) - len(u) for x, u in zip(xs, uses, strict=True))
        print(f"| {part} | {len(xs)} | {spread([len(x.proof.lines) for x in xs])} | {spread(back)} | {spread(front)} | {spread(shared)} | {unused} |")
    everything = [x for part, xs in groups.items() if part[:5] not in ("batch", "exams") for x in xs]
    print(f"\nBefore this step: {len(everything)} derivations, {sum(len(x.proof.lines) >= 50 for x in everything)} with 50 lines, {sum(len(x.proof.lines) >= 20 for x in everything)} with 20")
    longest = max(everything, key=lambda x: len(x.proof.lines))
    print(f"longest: {longest.part} {longest.name}, {len(longest.proof.lines)}")

    print("\n| Application | Unknowns | Rows | Lines | Divisions | Shared | Lines back | From the start | Padding |\n| --- | --: | --: | --: | --: | --: | --- | --- | --- |")
    for part in ("batches", "exams", "exams, written"):
        for x in [y for x in groups.get(part, []) for y in shorter(x)]:
            refs = list(references(x.proof))
            use = Counter(f for _, f in refs)
            pad = padding(x)
            shown = "none" if not pad else pad[0] if len(pad) == 1 else f"{len(pad)} places"
            print(
                f"| {x.name} | {x.unknowns} | {len(x.rows)} | {len(x.proof.lines)} | {sum(bool(o.divisor) for o in x.proof.lines)} | {sum(n > 1 for n in use.values())} "
                f"| {spread([b for b, _ in refs])} | {spread([f for _, f in refs])} | {shown} |"
            )
    for file in ("usual", "wide"):
        print(f"\nFinder, {file} limits (rounds, steps, facts, divisors; ms):")
        for name, work, ms, reply, _ in table(out / f"{file}.tsv"):
            print(f"  {name}: {reply} ({work}; {ms})")

    def text(x: Item) -> str:
        return ";".join(f"{','.join(map(str, cs))}:{k}" for cs, k in x.rows)

    kept = [(y, y is versions[-1]) for part in ("batches", "exams", "exams, written") for x in groups[part] for versions in [shorter(x)] for y in versions]
    every = [f"{x.name}\t{x.unknowns}\t{text(x)}\t{show(x.proof)}\n" for x, _ in kept]
    (out / "corpus.tsv").write_text("".join(every))
    parts = [one for one, (x, final) in zip(every, kept, strict=True) if final]
    # Three files of about equal work, for three processes.
    for i in range(3):
        (out / f"corpus.{i}").write_text("".join(parts[i::3]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
