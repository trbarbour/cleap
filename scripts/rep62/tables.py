#!/usr/bin/env python3
"""Step REP62: all normalized tight tables for up to six letters, found without Lean and without the certificate.

    python3 scripts/rep62/tables.py            count and check them
    python3 scripts/rep62/tables.py --print    print them too, one table a line
    python3 scripts/rep62/tables.py --modules  check that the certificates in the test modules are those of certificate.rs

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP62.md. A demand is a letter and a word without it. A word
serves it if it is that word once the letter is taken out. A tight table serves each demand once. This program fills in one
demand after another, the one with the fewest words left first. It shares no code with Lean or with certificate.rs.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from collections.abc import Iterator
from itertools import combinations, permutations
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parents[2]
EXPECTED: Final = {2: 1, 3: 1, 4: 3, 5: 21, 6: 6}

Demand = tuple[str, str]
Table = frozenset[str]


def over(letters: str) -> list[str]:
    return ["".join(t) for n in range(len(letters) + 1) for t in permutations(letters, n)]


def demands_of(word: str, letters: str) -> list[Demand]:
    return [(m, word.replace(m, "")) for m in letters]


class Search:
    """Exact cover: the open words, and for each demand that isn't served how many of them serve it."""

    def __init__(self, letters: str) -> None:
        self.demands: Final = {w: demands_of(w, letters) for w in over(letters)}
        self.serving: Final[dict[Demand, list[str]]] = defaultdict(list)
        for w, ds in self.demands.items():
            for d in ds:
                self.serving[d].append(w)
        self.open: set[str] = set(self.demands)
        self.left: dict[Demand, int] = {d: len(ws) for d, ws in self.serving.items()}
        self.chosen: list[str] = []

    def take(self, word: str) -> tuple[list[str], dict[Demand, int]]:
        served = {d: self.left.pop(d) for d in self.demands[word]}
        closed = [v for v in {v for d in served for v in self.serving[d]} if v in self.open]
        for v in closed:
            self.open.remove(v)
            for d in self.demands[v]:
                if d in self.left:
                    self.left[d] -= 1
        self.chosen.append(word)
        return closed, served

    def undo(self, closed: list[str], served: dict[Demand, int]) -> None:
        self.chosen.pop()
        for v in closed:
            self.open.add(v)
            for d in self.demands[v]:
                if d in self.left:
                    self.left[d] += 1
        self.left.update(served)

    def tables(self) -> Iterator[Table]:
        if not self.left:
            yield frozenset(self.chosen)
            return
        demand = min(self.left, key=lambda d: self.left[d])
        for word in [w for w in self.serving[demand] if w in self.open]:
            before = self.take(word)
            yield from self.tables()
            self.undo(*before)


def tables(letters: str) -> list[Table]:
    search = Search(letters)
    for pair in combinations(letters, 2):
        assert "".join(pair) in search.open
        search.take("".join(pair))
    return sorted(search.tables(), key=sorted)


def tight(table: Table, letters: str) -> bool:
    return all(sorted(w.replace(m, "") for w in table) == sorted(over(letters.replace(m, ""))) for m in letters)


def signature(table: Table, letters: str, i: int) -> Table:
    names = str.maketrans(letters.replace(letters[i], ""), letters[:-1])
    return frozenset(w.translate(names) for w in table if len(w) == len(letters) - 1 and letters[i] not in w)


def modules() -> None:
    with tempfile.TemporaryDirectory() as folder:
        program = str(Path(folder) / "certificate")
        subprocess.run(["rustc", "-O", "-o", program, str(ROOT / "scripts/rep62/certificate.rs")], check=True)
        source = "".join((ROOT / "Cleap/Tests" / f).read_text(encoding="utf-8") for f in ("REP62Small.lean", "REP62Six.lean"))
        for n in range(3, 7):
            lines = subprocess.run([program, str(n)], check=True, capture_output=True, text=True).stdout.rstrip()
            assert f"read [\n{lines}]" in source, f"another certificate for {n} letters"
    print("the certificates in the modules are those of certificate.rs")


def main() -> None:
    if "--modules" in sys.argv[1:]:
        modules()
        return
    for n, number in EXPECTED.items():
        letters = "abcdef"[:n]
        found = tables(letters)
        assert len(found) == len(set(found)) == number
        assert all(tight(t, letters) for t in found)
        print(f"{n} letters: {number} tables of {len(found[0])} words")
        if "--print" in sys.argv[1:]:
            for t in found:
                print(" ", " ".join(w or "epsilon" for w in sorted(t, key=lambda w: (len(w), w))))
    signatures = [{signature(t, letters, i) for t in found} for i in range(6)]
    print("signatures at each place:", [len(s) for s in signatures])
    apart = [(i + 1, j + 1) for i, j in combinations(range(6), 2) if signatures[i].isdisjoint(signatures[j])]
    print("places with no signature in common:", apart)
    assert (1, 3) in apart
    assert all("abdef" in t and "bcdef" not in t for t in found)
    print("each table has abdef, none has bcdef")


if __name__ == "__main__":
    assert __debug__, "assertions are needed"
    main()
