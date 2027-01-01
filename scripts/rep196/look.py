#!/usr/bin/env python3
"""Step REP196: which patterns of four absent lists can't belong to a table, if two fields g and h are in all four? A search outside Lean.

Needs python-sat. Nothing in Lean relies on it: the kernel hasn't checked these refutations, and no proof is written.

    python3 scripts/rep196/look.py --hard       the 13 classes of `classes` in REP196Star.lean that have two such fields, 5 minutes
    python3 scripts/rep196/look.py --common     all classes of step REP186A's patterns with two such fields or more, some hours

The faces without g and without h are tight, so each is one of six known tables (step REP62). There are 172 ways to put two of them together
(step REP74), 54 up to exchange and reading backwards. The other five fields are named in the order of their pairs, 0 to 4. For each way, and each
choice of which fields of the pattern these are, a solver looks for the face without one of the five. Its tails that lack g or h are known
from the two tight faces. The lists that lie in it are absent, in any orders, and may be equal. A choice is out if one face has no solution.
"""
import sys
import time
from collections.abc import Iterable, Iterator
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from multiprocessing import Pool
from pathlib import Path

from pysat.solvers import Cadical153

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep74"))
import check  # noqa: E402

Table = frozenset[str]
Way = tuple[Table, Table]  # the tails without g, and those without h
Face = tuple[int, str, tuple[str, ...]]  # the number of the way, the field that is left out, the lists that lack it
FIVE = "01234"

HARD = ["156 256 356 456", "1256 1256 3456 3456", "01256 356 456 456", "01256 3456 356 456", "0156 2356 456 456", "0156 256 356 456",
        "01256 256 3456 3456", "0156 2356 2456 3456", "01256 1256 3456 3456", "01256 01256 3456 3456",
        "01256 01356 23456 456", "01256 0156 23456 3456", "01356 02456 1256 3456"]


def renamed(table: Iterable[str], names: str) -> Table:
    return frozenset(w.translate(str.maketrans("abcdef", names)) for w in table)


def both(way: Way) -> tuple[Table, Table]:
    """The tails without g and h, as each of the two faces has them."""
    return frozenset(w for w in way[0] if "h" not in w), frozenset(w for w in way[1] if "g" not in w)


@cache
def ways() -> list[Way]:
    """The 172 ways to put two tight faces together, one of each class."""
    def faces(y: str) -> list[Table]:
        return [renamed(t, FIVE[:i] + y + FIVE[i:]) for t in check.normal_tables(6) for i in range(6)]

    def turns(w: Way) -> Iterator[Way]:
        exchange, back = str.maketrans("gh", "hg"), str.maketrans(FIVE, FIVE[::-1])
        for a, b in (w, tuple(frozenset(v[::-1].translate(back) for v in t) for t in w)):
            yield a, b
            yield frozenset(v.translate(exchange) for v in b), frozenset(v.translate(exchange) for v in a)

    first, second = faces("h"), faces("g")
    found = [w for w in product(first, second) if len(set(both(w))) == 1]
    assert len(found) == 172
    seen: set[Way] = set()
    out = []
    for w in found:
        if w not in seen:
            out.append(w)
            seen.update(turns(w))
    assert len(out) == 54
    return out


def words(fields: str) -> list[str]:
    return ["".join(p) for k in range(len(fields) + 1) for p in permutations(fields, k)]


def possible(fields: str, lists: Iterable[str], known: Table | None) -> bool:
    """Whether there is a table for the fields that has the empty tail and lacks just these lists, each in some order. `known`: its tails that
    lack g or h, if they are known."""
    tails = words(fields)
    var = {w: i + 1 for i, w in enumerate(tails)}
    top = len(tails)
    absent: list[dict[str, int]] = []
    with Cadical153() as solver:
        solver.add_clause([var[""]])
        for fs in lists:
            order = {}
            for p in permutations(fs):
                top += 1
                order["".join(p)] = top
            solver.add_clause(list(order.values()))
            for a, b in combinations(order.values(), 2):
                solver.add_clause([-a, -b])
            for w, a in order.items():
                solver.add_clause([-a, -var[w]])
            # lists with the same fields can change places, so their orders are sorted
            for other in absent:
                if set(next(iter(other))) == set(fs):
                    for p, a in other.items():
                        for q, b in order.items():
                            if p > q:
                                solver.add_clause([-a, -b])
            absent.append(order)
        if known is not None:
            for w in tails:
                if "g" not in w or "h" not in w:
                    solver.add_clause([var[w] if w in known else -var[w]])
        for x in fields:
            for u in words(fields.replace(x, "")):
                serve = [u] + [u[:i] + x + u[i:] for i in range(len(u) + 1)]
                more = []  # whether each absent list becomes u without x
                for order in absent:
                    es = [order[w] for w in serve if w in order]
                    if es:
                        top += 1
                        for e in es:
                            solver.add_clause([-e, top])
                        solver.add_clause([-top, *es])
                        more.append(top)
                # just 1 + (how many of them) tails become u
                lits = [var[w] for w in serve] + [-e for e in more]
                want = 1 + len(more)
                for c in combinations(lits, len(lits) - want + 1):
                    solver.add_clause(list(c))
                for c in combinations(lits, want + 1):
                    solver.add_clause([-a for a in c])
        return bool(solver.solve())


def face(f: Face) -> tuple[Face, bool]:
    way, x, lists = f
    known = ways()[way][0] | ways()[way][1]
    return f, possible(FIVE.replace(x, "") + "gh", lists, known)


def common() -> list[str]:
    """The classes of step REP186A's patterns with two fields or more in all lists. A mask has a bit for each list that has the field."""
    def bits(m: int, j: int) -> bool:
        return bool(m >> j & 1)

    def least(p: tuple[int, ...]) -> tuple[int, ...]:
        return min(tuple(sorted(sum(bits(m, s[j]) << j for j in range(4)) for m in p)) for s in permutations(range(4)))

    found, count = set(), 0
    for p in combinations_with_replacement(range(16), 7):
        rows = [[bits(m, j) for m in p] for j in range(4)]
        size = [sum(r) for r in rows]
        if min(size) < 3 or size.count(7) > 2 or p.count(15) > 3 or sum(m.bit_count() >= 3 for m in p) > 5:
            continue
        for m in set(p):
            out = [j for j in range(4) if not bits(m, j)]
            if len(out) == 1 and size[out[0]] < 4 or len(out) == 2 and size[out[0]] == 3 and rows[out[0]] == rows[out[1]]:
                break
        else:
            count += 1
            if p.count(15) >= 2:
                found.add(least(p))
    assert count == 16514
    return [" ".join("".join(str(i) for i, m in enumerate(p) if bits(m, j)) for j in range(4)) for p in sorted(found)]


def main() -> None:
    classes = {"--hard": lambda: HARD, "--common": common}[sys.argv[1]]()
    known: dict[Face, bool] = {}
    left = 0
    # controls: step REP150's pair 012 and 345 has a table, a star has none, and a star of five fields has one
    assert possible("0123gh", ["012", "3gh"], None) and possible("012gh", ["0gh", "1gh", "2gh"], None)
    assert not possible("0123gh", ["0gh", "1gh", "2gh"], None)
    ways()  # once, before the processes start
    with Pool() as pool:
        for text in classes:
            assert all("5" in w and "6" in w for w in text.split()), text  # they become g and h
            start = time.time()
            choices: dict[tuple[str, ...], list[tuple[str, tuple[str, ...]]]] = {}
            for place in permutations(FIVE):
                # the fields 5 and 6 of a class are in all lists
                lists = ["".join(sorted(place[int(c)] for c in w if c in FIVE)) + "gh" for w in text.split()]
                choices[tuple(sorted(lists))] = [(x, tuple(sorted(w for w in lists if x not in w))) for x in FIVE]
            alive = [(w, c) for w in range(len(ways())) for c in choices]
            every, searched = len(alive), 0
            for size in (4, 0, 3, 2, 1):
                todo = {(w, x, ls) for w, c in alive for x, ls in choices[c] if len(ls) == size} - set(known)
                known.update(pool.imap_unordered(face, sorted(todo), chunksize=8))
                searched += len(todo)
                alive = [(w, c) for w, c in alive if all(known[w, x, ls] for x, ls in choices[c] if len(ls) == size)]
            left += bool(alive)
            print(f"{text}: {every} choices, {len(alive)} left, {searched} searches, {time.time() - start:.0f} s", flush=True)
    print(f"{len(classes)} classes, {left} left")


if __name__ == "__main__":
    main()
