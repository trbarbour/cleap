#!/usr/bin/env python3
"""Step REP120: how many ways three tight six-field faces of a table for seven fields go together. Without Lean.

    python3 scripts/rep120/kinds.py      # some seconds

Letters are fields, words are tails, "-" is the empty one. A face lacks one letter and is a tight table for the other six
(step REP61). By step REP62 there are six such tables up to names, and scripts/rep74/check.py finds them. Two faces go
together if they have the same words without both missing letters.

* The 430 choices of step REP112: the first face lacks "6" and has the names of its normal form, the others have any names.
* A renaming takes a choice to another one. The kinds are the choices up to names, and up to names and direction. Each kind
  comes from three choices, one for each face that can be the first, or from one if a renaming turns its three faces round.
* The kinds whose pairs are one linear order, straight from the six tables. They are compared with the lists `good`, `certs`
  and `left` in Cleap/Tests/REP120Three.lean.
"""
import re
import sys
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "rep74"))
sys.dont_write_bytecode = True
import check  # noqa: E402

ALL = "0123456"
Table = frozenset[str]
Face = tuple[int, int]
Kind = tuple[Face, ...]
TABLES: list[Table] = [frozenset(t) for t in check.normal_tables(6)]


def named(table: Table, names: str) -> Table:
    tr = str.maketrans("abcdef", names)
    return frozenset(w.translate(tr) for w in table)


def without(table: Table, x: str) -> Table:
    return frozenset(w for w in table if x not in w)


def backwards(words: Table) -> Table:
    return frozenset(w[::-1] for w in words)


def choices() -> list[dict[str, Table]]:
    """Three faces that go together. The first one lacks 6 and has the names of its normal form."""
    faces: dict[str, dict[Table, list[Table]]] = {m: defaultdict(list) for m in ALL[:6]}
    for m in ALL[:6]:
        for p in permutations(ALL.replace(m, "")):
            for t in TABLES:
                f = named(t, "".join(p))
                faces[m][without(f, "6")].append(f)
    first = [named(t, ALL[:6]) for t in TABLES]
    two = [(t, m, f) for t in first for m in ALL[:6] for f in faces[m][without(t, m)]]
    return [{"6": t, m: f, n: g} for t, m, f in two for n in ALL[:6] if n > m for g in faces[n][without(t, n)]
            if without(g, m) == without(f, n)]


def listings(words: Table) -> list[str]:
    """The orders of the letters by how many pairs each begins. Letters with equal numbers come in any order."""
    level: dict[int, list[str]] = defaultdict(list)
    for x in ALL:
        level[sum(x + y in words for y in ALL if y != x)].append(x)
    blocks = [["".join(p) for p in permutations(level[k])] for k in sorted(level, reverse=True)]
    return ["".join(p) for p in product(*blocks)]


def canon(words: Table, missing: str, directions: bool) -> tuple[tuple[tuple[str, ...], str], int]:
    """The least form of a kind, and how many renamings (and turns) give it, which is the size of the stabiliser."""
    forms = []
    for t in [words, backwards(words)] if directions else [words]:
        for o in listings(t):
            tr = str.maketrans(o, ALL)
            forms.append((tuple(sorted(w.translate(tr) for w in t)), "".join(sorted(missing.translate(tr)))))
    least = min(forms)
    return least, forms.count(least)


def linear(words: Table) -> bool:
    return len(listings(words)) == 1


def count(found: list[dict[str, Table]]) -> None:
    for directions in (False, True):
        kinds: Counter[tuple[tuple[str, ...], str]] = Counter()
        size: dict[tuple[tuple[str, ...], str], int] = {}
        for c in found:
            k, s = canon(frozenset().union(*c.values()), "".join(c), directions)
            kinds[k] += 1
            size[k] = s
        lines = sum(linear(frozenset(k[0])) for k in kinds)
        print(f"up to names{' and direction' if directions else ''}: {len(kinds)} kinds, {lines} with one linear order")
        if not directions:
            by = Counter((n, size[k], linear(frozenset(k[0]))) for k, n in kinds.items())
            for (n, s, line), m in sorted(by.items()):
                print(f"  {m} kinds from {n} choices each, stabiliser of order {s}, {'linear' if line else 'a cycle'}")
            assert all(n * s == 3 for n, s, _ in by) and (len(kinds), lines) == (154, 110)
            assert sum(3 // s * m for (_, s, _), m in by.items()) == len(found)
        else:
            assert (len(kinds), lines) == (85, 59)
    # step REP112's count: letters with equal numbers of pairs were put in one arbitrary order
    old: set[tuple[Table, str]] = set()
    for c in found:
        w = frozenset().union(*c.values())
        o = sorted(ALL, key=lambda x: -sum(x + y in w for y in ALL if y != x))
        tr, turn = str.maketrans("".join(o), ALL), str.maketrans(ALL, ALL[::-1])
        a = (frozenset(v.translate(tr) for v in w), "".join(sorted("".join(c).translate(tr))))
        b = (backwards(frozenset(v.translate(turn) for v in a[0])), "".join(sorted(a[1].translate(turn))))
        if b not in old:
            old.add(a)
    lines = sum(linear(w) for w, _ in old)
    print(f"step REP112 counted {len(old)}: {lines} linear, and {len(old) - lines} for the {85 - 59} kinds with a cycle")
    assert (len(old), lines) == (113, 59)


FACES: dict[Face, Table] = {(m, b): named(t, ALL.replace(str(m), "")) for m in range(7) for b, t in enumerate(TABLES)}


def agree(a: Face, b: Face) -> bool:
    return without(FACES[a], str(b[0])) == without(FACES[b], str(a[0]))


def words_of(k: Kind) -> Table:
    return frozenset().union(*(FACES[f] for f in k))


def lean_lists() -> tuple[set[Kind], dict[int, list[Kind]], list[Kind]]:
    """`good`, `certs` and `left`."""
    text = (ROOT / "Cleap/Tests/REP120Three.lean").read_text()

    def body(name: str) -> str:
        return re.search(rf"\ndef {name} .*?:= \[\n(.*?)\n\n", text, re.S)[1]

    def kinds(s: str) -> list[Kind]:
        return [tuple((int(m), int(b)) for m, b in re.findall(r"\((\d), (\d)\)", k))
                for k in re.findall(r"\[(\(\d, \d\)(?:,\s+\(\d, \d\))*)\]", s)]
    good = {((int(a), int(b)), (int(c), int(d)))
            for a, b, c, d in re.findall(r"\(\((\d), (\d)\), \((\d), (\d)\)\)", body("good"))}
    parts = re.split(r"\((\d+), \[(?=\[)", body("certs"))
    return good, {int(j): kinds("[" + s if not s.startswith("[") else s) for j, s in zip(parts[1::2], parts[2::2])}, kinds(body("left"))


def numbers(good: set[Kind]) -> list[int]:
    """The number in Lean of each table here, read from the pairs that agree. `compare` then checks everything else."""
    mine = {(a, b) for a in FACES for b in FACES if a[0] < b[0] and agree(a, b)}
    fit = [p for p in permutations(range(6)) if {((m, p[b]), (n, p[c])) for (m, b), (n, c) in mine} == good]
    assert len(mine) == 128 and fit
    return list(fit[0])


def lines() -> dict[Kind, Table]:
    """All kinds with one linear order: their faces are normal tables with the letters in order."""
    return {k: words_of(k) for ms in combinations(range(7), 3) for bs in product(range(6), repeat=3)
            for k in [tuple(zip(ms, bs))] if all(agree(a, b) for a, b in combinations(k, 2))}


def flip(words: Table) -> Table:
    return frozenset("".join(str(6 - int(x)) for x in reversed(w)) for w in words)


def compare() -> None:
    good, certs, left = lean_lists()
    to = numbers(good)
    kinds = {tuple((m, to[b]) for m, b in k): w for k, w in lines().items()}
    same = {w: k for k, w in kinds.items()}
    back = {k: same[flip(w)] for k, w in kinds.items()}
    out = {k for ks in certs.values() for k in ks}
    print(f"one linear order: {len(kinds)} kinds, {sum(k == b for k, b in back.items())} the same backwards; "
          f"missing letters {dict(Counter(''.join(str(m) for m, _ in k) for k in kinds))}")
    both = out | {back[k] for k in out}
    print(f"in the Lean file: {len(out)} kinds with weights, with their mirror images {len(both)}, and {len(left)} left")
    assert len(kinds) == 110 and len(set(left)) == len(left) == 47 and both | set(left) == set(kinds) and not both & set(left)
    pairs = len({min(k, back[k]) for k in left})
    print(f"up to direction {len({min(k, b) for k, b in back.items()})} kinds, {pairs} of them left")


if __name__ == "__main__":
    found = choices()
    print(f"{len(found)} choices")
    assert len(found) == 430
    count(found)
    compare()
