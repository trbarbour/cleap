#!/usr/bin/env python3
"""Step REP121: which single lists can be absent, by a SAT solver. Without Lean, and written from the definitions.

    python3 scripts/rep121/places.py            # six fields: a minute
    python3 scripts/rep121/places.py --seven    # and what this leaves for seven fields: some minutes

It needs python-sat (pip install python-sat). Nothing in Lean relies on it.

Letters are fields, by their places in the order of the pairs, so all pairs run forwards. A demand is a letter m and a word u
without it. The table has one word for each demand, that is, a word that is u without m, and one more for each absent list
that is u without m. The empty word is there.

* Six fields and one absent list q of four, five or six fields. A found table is counted again. For four and five fields the
  lists are compared with those of Cleap/Tests/REP121Single.lean.
* --seven: two absent lists p and q with the seven sizes of step REP117. Without a field that only p has, q is the only one,
  so it must be among the lists above, and the other way round. The solver then looks for a table for each pair that is left.
  "No table" is the solver's answer here. It isn't proved in Lean.
"""
import re
import sys
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from pysat.solvers import Cadical153

ROOT = Path(__file__).parent.parent.parent
Word = tuple[int, ...]
SIZES = [(4, 4, 1), (4, 4, 2), (4, 4, 3), (5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)]


def without(m: int, w: Word) -> Word:
    return tuple(x for x in w if x != m)


class Fields:
    """The words and demands for the letters below n."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.words: list[Word] = [w for k in range(n + 1) for w in permutations(range(n), k)]
        self.number = {w: i + 1 for i, w in enumerate(self.words)}
        self.demands = {(m, u): [self.number[u]] + [self.number[u[:i] + (m,) + u[i:]] for i in range(len(u) + 1)]
                        for m in range(n) for u in self.words if m not in u}

    def extra(self, gone: list[Word]) -> Counter[tuple[int, Word]]:
        return Counter((m, without(m, g)) for m in range(self.n) for g in gone)

    def table(self, gone: list[Word]) -> list[Word] | None:
        """A table without the words `gone`, if the solver finds one."""
        number, extra = self.number, self.extra(gone)
        clauses = [[number[()]]] + [[-number[g]] for g in gone]
        for a, b in combinations(range(self.n), 2):
            clauses += [[number[a, b]], [-number[b, a]]]
        for d, ws in self.demands.items():
            k = 1 + extra[d]
            clauses += [[-w for w in c] for c in combinations(ws, k + 1)]
            clauses += [list(c) for c in combinations(ws, len(ws) - k + 1)]
        with Cadical153(bootstrap_with=clauses) as solver:
            if not solver.solve():
                return None
            found = [self.words[i - 1] for i in solver.get_model() if i > 0]
        self.check(found, gone)
        return found

    def check(self, table: list[Word], gone: list[Word]) -> None:
        """Count the table again, by erasing letters."""
        assert () in table and not set(gone) & set(table)
        have = Counter((m, without(m, w)) for m in range(self.n) for w in table)
        assert have == Counter(self.demands.keys()) + self.extra(gone)


def back(q: Word, n: int) -> Word:
    """Read backwards, with the places from the other end."""
    return tuple(n - 1 - x for x in reversed(q))


def show(q: Word) -> str:
    return "".join(map(str, q))


def six() -> set[Word]:
    fields, possible = Fields(6), set()
    for k in (4, 5, 6):
        lists = [q for q in permutations(range(6), k) if q <= back(q, 6)]
        found = [q for q in lists if fields.table([q])]
        both = {r for q in found for r in (q, back(q, 6))}
        possible |= both
        print(f"{k} fields: {len(both)} of {len(list(permutations(range(6), k)))} lists are possible:",
              *map(show, sorted(both)))
    text = (ROOT / "Cleap/Tests/REP121Single.lean").read_text()
    lean = {tuple(map(int, q.split(", "))) for q in re.findall(r"^  \(\[([\d, ]+)\], 0x", text, re.M)}
    assert lean | {back(q, 6) for q in lean} == {q for q in possible if len(q) < 6}
    print("the lists of four and five fields are those of Lean")
    return possible


def seven(possible: set[Word]) -> None:
    def fine(q: Word, a: int) -> bool:
        return tuple(x - (x > a) for x in q) in possible

    lists = {k: [(q, frozenset(a for a in range(7) if a not in q and fine(q, a))) for q in permutations(range(7), k)]
             for k in (4, 5, 6)}
    # a control: with six fields two lists like 0123 and 1032 can be absent (step REP112, `six_fields`)
    control = Fields(6)
    assert any(control.table([(a, b, c, d), (b, a, d, c)]) for a, b, c, d in permutations(range(6), 4))
    fields, total = Fields(7), 0
    for size in SIZES:
        pairs: set[tuple[Word, Word]] = set()
        for p, sp in lists[size[0]]:
            for q, sq in lists[size[1]] if sp else []:
                if len(set(p) & set(q)) == size[2] and set(p) - set(q) <= sq and set(q) - set(p) <= sp:
                    same = [(p, q), (back(p, 7), back(q, 7))]
                    if len(p) == len(q):
                        same += [(b, a) for a, b in same]
                    pairs.add(min(same))
        tables = sum(fields.table([p, q]) is not None for p, q in sorted(pairs))
        total += len(pairs)
        print(f"sizes {size[0]}, {size[1]}, common {size[2]}: {len(pairs)} pairs left, {tables} with a table", flush=True)
    print(f"{total} pairs in all, up to exchange and mirror image")


def main() -> None:
    possible = six()
    if "--seven" in sys.argv:
        seven(possible)


if __name__ == "__main__":
    main()
