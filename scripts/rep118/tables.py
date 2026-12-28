#!/usr/bin/env python3
"""Step REP118: which parts of a table are tight, and the order of the pairs. Without Lean.

A table has the surplus p, q if, without any field m, each list over the other fields is there once, and p and q without m
once more. The tables are counted here. `--find` finds others with a SAT solver (python-sat).
"""
import sys
from collections import Counter
from itertools import chain, combinations, combinations_with_replacement, permutations

Word = tuple[int, ...]


def words(fields: tuple[int, ...]) -> list[Word]:
    return [p for k in range(len(fields) + 1) for p in permutations(fields, k)]


def drop(m: int, w: Word) -> Word:
    return tuple(x for x in w if x != m)


def parts(n: int) -> list[tuple[int, ...]]:
    return [c for k in range(2, n + 1) for c in combinations(range(n), k)]


def fits(table: list[Word], extra: list[Word], fields: tuple[int, ...]) -> bool:
    """Counted from the definition."""
    return all(Counter(drop(m, w) for w in table) == Counter(words(drop(m, fields))) + Counter(drop(m, r) for r in extra)
               for m in fields)


TABLES: dict[str, tuple[Word, Word, str]] = {
    "split": ((0, 1, 2, 3), (0, 1, 2, 4),
        "- 10 20 21 30 31 32 40 41 42 43 012 013 014 023 024 034 123 124 134 234 0312 0412 1023 1024 1043 1320 "
        "1420 2013 2014 2043 2143 2310 2410 3021 3041 3042 3140 3142 3240 3241 4021 4031 4032 4130 4132 4230 4231 "
        "01324 01423 02314 02413 04321 10342 12304 12403 14302 20341 21340 24301 30124 32104 34102 34201 40123 "
        "42103 43120 "),
    "cycle": ((0, 1, 2), (0, 1, 3, 4),
        "- 01 12 20 30 31 32 40 41 42 43 021 023 024 034 102 103 104 134 213 214 234 0132 0142 0143 0341 1230 "
        "1240 1340 1432 2031 2041 2043 2431 3012 3014 3042 3124 3210 3240 3421 4012 4013 4032 4123 4210 4230 4310 "
        "01234 03214 04213 04312 10243 10342 13204 14203 20134 21430 23104 23401 24103 30241 31402 34120 40231 "
        "41302 43201 "),
}


def read(text: str) -> list[Word]:
    return [() if w == "-" else tuple(map(int, w)) for w in text.split()]


def orders(table: list[Word], n: int) -> int:
    """How many listings of the fields all pairs run along."""
    pairs = [w for w in table if len(w) == 2]
    return sum(all(o.index(x) < o.index(y) for x, y in pairs) for o in permutations(range(n)))


def small(name: str) -> None:
    p, q, text = TABLES[name]
    table = read(text)
    assert len(table) == len(set(table)) == 67 and () in table and p not in table and q not in table
    assert fits(table, [p, q], tuple(range(5)))
    tight = []
    for ts in parts(5):
        part = [w for w in table if set(w) <= set(ts)]
        assert fits(part, [], ts) == (not set(p) <= set(ts) and not set(q) <= set(ts))
        if fits(part, [], ts):
            tight.append(ts)
    largest = [t for t in tight if not any(set(t) < set(u) for u in tight)]
    print(f"{name}: 67 tails, both lists absent, {orders(table, 5)} listing(s) for the pairs, largest tight parts",
          *("".join(map(str, t)) for t in largest))


def three_fields() -> None:
    """All tables for three fields with one list too many: is there one listing for the pairs?"""
    ws = words((0, 1, 2))
    seen: Counter[tuple[int, bool, bool]] = Counter()
    for rest in combinations(ws[1:], 5):
        table = [(), *rest]
        for (r,) in combinations_with_replacement(ws, 1):
            if fits(table, [r], (0, 1, 2)):
                seen[len(r), r in table, orders(table, 3) == 1] += 1
    for (length, there, one), count in sorted(seen.items()):
        print(f"three fields, one list with {length}, {'there' if there else 'absent'}: {count} tables, "
              f"{'one listing' if one else 'not one listing'}")


def shapes() -> None:
    """The largest parts of seven fields without a whole list, from the definition."""
    for a, b, c in [(4, 4, 1), (4, 4, 2), (4, 4, 3), (5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)]:
        p, q = set(range(a)), set(chain(range(c), range(a, a + b - c)))
        tight = [set(t) for t in parts(7) if not p <= set(t) and not q <= set(t)]
        largest = Counter(len(t) for t in tight if not any(t < u for u in tight))
        assert largest == Counter({6: c, 5: (a - c) * (b - c)}), (a, b, c, largest)
        print(f"shape {a} {b} {c}: {len(tight)} tight parts, the largest: {largest[6]} with six fields, "
              f"{largest[5]} with five")


def find(p: Word, q: Word, there: list[Word]) -> list[Word] | None:
    from pysat.solvers import Cadical153

    ws = words(tuple(range(5)))
    var = {w: i + 1 for i, w in enumerate(ws)}
    with Cadical153() as s:
        for w in [(), *there]:
            s.add_clause([var[w]])
        for w in (p, q):
            s.add_clause([-var[w]])
        for m in range(5):
            groups: dict[Word, list[int]] = {}
            for w in ws:
                groups.setdefault(drop(m, w), []).append(var[w])
            for u, vs in groups.items():
                k = 1 + (drop(m, p) == u) + (drop(m, q) == u)
                for c in combinations(vs, k + 1):
                    s.add_clause([-v for v in c])
                for c in combinations(vs, len(vs) - k + 1):
                    s.add_clause(list(c))
        return [w for w in ws if s.get_model()[var[w] - 1] > 0] if s.solve() else None


if __name__ == "__main__":
    for name in TABLES:
        small(name)
    three_fields()
    shapes()
    if "--find" in sys.argv[1:]:
        for name, there in ("split", []), ("cycle", [(0, 1), (1, 2), (2, 0)]):
            p, q, _ = TABLES[name]
            table = find(p, q, there)
            assert table is not None and fits(table, [p, q], tuple(range(5)))
            print(f"{name}: a table found")
