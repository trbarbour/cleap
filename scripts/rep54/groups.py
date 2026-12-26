#!/usr/bin/env python3
"""Step REP54: the forced groups of orders, computed again without Lean.

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP54.md. The theorems are in Cleap/Bridge/REP54Chain.lean,
REP54Need.lean and Cleap/Tests/REP54Five.lean. This program shares no code with them. It uses the trees of choices of
scripts/rep45/orders.py. It checks finitely many cases and proves nothing for all numbers of fields.

An order is (fields before the result, fields after it), and may ask for every field.
"""
from __future__ import annotations

import sys
from itertools import combinations, permutations
from pathlib import Path
from typing import Final, Iterable

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep45"))
from orders import Field, Order, See, Witness, hide, seen, swap, wait  # noqa: E402

X: Final = 1  # the coin that shows the difference
LOW: Final = {3: 18, 4: 57, 5: 226, 6: 1099}


def orders(n: int) -> list[Order]:
    """All orders: also those that ask for every field."""
    return [(g, t) for size in range(n + 1) for g in combinations(range(n), size) for r in range(n - size + 1)
            for t in permutations([i for i in range(n) if i not in g], r)]


def group(before: tuple[int, ...], u: tuple[int, ...], m: int) -> set[Order]:
    """The tail `u`, alone or with `m` anywhere."""
    return {(before, u)} | {(before, u[:i] + (m,) + u[i:]) for i in range(len(u) + 1)}


def chain(length: int, extras: int) -> Witness:
    """The fields 0 to `length` - 1 are the tail, then come the extra ones, and the last one is `m`."""
    def p(j: int) -> int:
        return 2 * j

    def link(j: int) -> Field:
        no, yes = (True, wait(X)) if j == length else (wait(p(j), p(j) + 1), wait(p(j) + 1, p(j)))
        return wait(*(v for v in range(2 * j) if v != X), end=See(p(j - 1), no, yes))

    env = tuple(link(j) for j in range(1, length + 1)) + (wait(*range(2 * length)),) * extras + (wait(0),)
    return Witness(env, swap(length + extras))


def differs(w: Witness, among: Iterable[Order]) -> set[Order]:
    return {o for o in among if seen(w.env, w.pieces[0], o) != seen(w.env, w.pieces[1], o)}


def disjoint_groups(n: int) -> int:
    """So many disjoint forced groups. For each `g` one field `m` is chosen, and `u` runs over the rest."""
    met: set[Order] = set()
    count = 0
    for size in range(n + 1):
        for g in combinations(range(n), size):
            left = [i for i in range(n) if i not in g]
            if len(left) == 1:
                groups = [{(g, ())}, {(g, (left[0],))}]
            elif left:
                # The empty tail is forced alone. The group of `u = ()` would be a larger set.
                tails = [u for r in range(1, len(left)) for u in permutations(left[1:], r)]
                groups = [{(g, ())}] + [group(g, u, left[0]) for u in tails]
            else:
                groups = [{(g, ())}]
            for s in groups:
                assert not s & met
                met |= s
            count += len(groups)
    return count


def main() -> None:
    assert [len(orders(n)) for n in range(6)] == [1, 3, 10, 38, 168, 872]
    for n in range(2, 6):
        for length in range(1, n):
            assert differs(chain(length, n - 1 - length), orders(n)) == group((), tuple(range(length)), n - 1)
        print(f"{n} fields: each tail of 1 to {n - 1} fields is forced up to one field, among {len(orders(n))} orders")
    after = [o for o in orders(6) if not o[0]]
    for length in (1, 2, 3):
        assert differs(chain(length, 5 - length), after) == group((), tuple(range(length)), 5)
    print(f"6 fields: the same for tails of 1 to 3, among the {len(after)} orders with nothing before the result")
    behind = hide(1, chain(2, 1), 5)
    assert differs(behind, orders(5)) == group((0,), (1, 2), 4)
    print("5 fields: the same behind one field, for a tail of 2 and an extra field")

    for n, low in LOW.items():
        assert disjoint_groups(n) == low
    print("disjoint forced groups for 3, 4, 5 and 6 fields:", *LOW.values())

    # Broken: an extra field that waits for one coin only leaves the difference to be seen after it.
    whole = chain(2, 2)
    broken = Witness(whole.env[:3] + (wait(0),) + whole.env[4:], whole.pieces)
    assert ((), (0, 3, 1)) in differs(broken, orders(5)) > group((), (0, 1), 4)
    # Broken: a last field that always tosses the last coin shows nothing.
    blind = Witness((whole.env[0], wait(0, 2, 3, X)) + whole.env[2:], whole.pieces)
    assert differs(blind, orders(5)) == set()
    print("two broken environments are told apart from these")


if __name__ == "__main__":
    main()
