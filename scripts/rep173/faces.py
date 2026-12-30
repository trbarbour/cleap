#!/usr/bin/env python3
"""Step REP173: the seventh face beside a word of four fields.

Leave out one of seven fields and let the surplus word have the fields 1 2 3 4 (early) or 2 3 4 5 (late). The four faces of
its own fields are tight tables, which step REP94 names. Three faces are left, and each has the word as its surplus.

  faces.py --certificates early|late   the numbers of Cleap/Tests/REP173Certs.lean (a second or two)
  faces.py --solve                     for which words and faces there is a table (needs python-sat, a minute)

It shares no code with Lean. The tables of six fields come from step REP74's program.
"""

import argparse
import sys
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import combinations, permutations
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep74"))
import check  # noqa: E402

NAMES = "0123456"
SIX = "012345"
FIELDS = {"early": "1234", "late": "2345"}
Table = frozenset[str]


def without(field: str, word: str) -> str:
    return word.replace(field, "")


def words(fields: str) -> list[str]:
    return ["".join(p) for size in range(len(fields) + 1) for p in permutations(fields, size)]


def insert(field: str, word: str) -> list[str]:
    return [word[:i] + field + word[i:] for i in range(len(word) + 1)]


def agree(faces: dict[str, Table], x: str, y: str) -> bool:
    return {w for w in faces[x] if y not in w} == {w for w in faces[y] if x not in w}


def tight(fields: str) -> dict[str, Table]:
    """The four tight faces, with step REP74's tables on the other fields in their order. There is one choice (REP94)."""
    tables = [frozenset(t) for t in check.normal_tables(6)]
    found: list[dict[str, Table]] = []

    def go(faces: dict[str, Table]) -> None:
        if len(faces) == len(fields):
            found.append(faces)
            return
        x = fields[len(faces)]
        for table in tables:
            rename = dict(zip("abcdef", without(x, NAMES)))
            more = faces | {x: frozenset("".join(rename[c] for c in w) for w in table)}
            if all(agree(more, x, y) for y in faces):
                go(more)

    go({})
    assert len(found) == 1, len(found)
    return found[0]


# --- the certificates ---------------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Search:
    """The face without `x`, its fields named 0 to 5. The surplus word is then 4321."""

    kind: str
    word: str = "4321"

    def start(self) -> list[str]:
        x = {"early": "5", "late": "1"}[self.kind]
        known = {w for face in tight(FIELDS[self.kind]).values() for w in face if x not in w}
        down = {c: c if c < x else str(int(c) - 1) for c in NAMES}
        return sorted(("".join(down[c] for c in w) for w in known), key=lambda w: (len(w), w))

    def goes(self, word: str, table: list[str]) -> bool:
        for m in SIX:
            same = sum(without(m, w) == without(m, word) for w in table)
            if same > (1 if without(m, word) == without(m, self.word) else 0):
                return False
        return True

    def add(self, word: str, table: list[str]) -> list[str] | None:
        return table if word in table else [word, *table] if self.goes(word, table) else None

    def starts(self) -> list[list[str]]:
        """All choices of two tails for each demand of the surplus word."""
        tables = [self.start()]
        for m in SIX:
            rest = without(m, self.word)
            servers = [w for w in [rest, *insert(m, rest)] if w != self.word]
            tables = [
                two
                for table in tables
                for v, w in combinations(servers, 2)
                for one in [self.add(v, table)]
                if one is not None
                for two in [self.add(w, one)]
                if two is not None
            ]
        return tables


def refutations(tables: list[list[str]]) -> Iterator[list[int]]:
    """For each start a walk: the number of a demand that has no server left, or of one whose servers are tried in turn."""
    every = words(SIX)
    number = {word: i for i, word in enumerate(sorted(every))}
    serves = {(m, u): [u, *insert(m, u)] for u in every for m in SIX if m not in u}
    order = sorted(serves, key=lambda d: (len(d[1]), d))

    def demands(word: str) -> frozenset[tuple[str, str]]:
        return frozenset((m, without(m, word)) for m in SIX)

    def refute(served: frozenset[tuple[str, str]]) -> list[int]:
        best: tuple[tuple[str, str], list[str]] | None = None
        for d in order:
            if d in served:
                continue
            left = [w for w in serves[d] if not demands(w) & served]
            if best is None or len(left) < len(best[1]):
                best = (d, left)
            if not left:
                break
        assert best is not None, "a table"
        return [number[best[0][0] + best[0][1]], *(n for w in best[1] for n in refute(served | demands(w)))]

    for table in tables:
        yield refute(frozenset(d for w in table for d in demands(w)))


# --- the solver ---------------------------------------------------------------------------------------------------------


def has_table(kind: str, faces: dict[str, Table], word: str, x: str) -> bool:
    from pysat.card import CardEnc  # type: ignore[import-untyped]
    from pysat.solvers import Cadical153  # type: ignore[import-untyped]

    fields = without(x, NAMES)
    var = {w: i + 1 for i, w in enumerate(words(fields))}
    known = frozenset[str]().union(*faces.values())
    top = len(var)
    with Cadical153() as solver:
        for w, v in var.items():
            if not set(FIELDS[kind]) <= set(w):
                solver.add_clause([v if w in known else -v])
        solver.add_clause([-var[word]])
        for m in fields:
            by: dict[str, list[int]] = {}
            for w, v in var.items():
                by.setdefault(without(m, w), []).append(v)
            for u, servers in by.items():
                exact = CardEnc.equals(servers, 2 if u == without(m, word) else 1, top_id=top)
                top = max(top, exact.nv)
                solver.append_formula(exact.clauses)
        return bool(solver.solve())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--certificates", choices=sorted(FIELDS))
    group.add_argument("--solve", action="store_true")
    options = parser.parse_args()
    if options.certificates:
        walks = list(refutations(Search(options.certificates).starts()))
        print(", ".join(str(n) for walk in walks for n in [*walk, 0]))
        sizes = [len(walk) for walk in walks]
        print(f"{options.certificates}: {len(walks)} starts, {sum(sizes)} steps, longest {max(sizes)}", file=sys.stderr)
        return
    for kind, own in FIELDS.items():
        faces = tight(own)
        for word in map("".join, permutations(own)):
            left = [x for x in NAMES if x not in own and has_table(kind, faces, word, x)]
            if left:
                print(f"{kind}: word {word} has a table on the face without {', '.join(left)}")
        print(f"{kind}: 24 words and 3 faces tried")


if __name__ == "__main__":
    main()
