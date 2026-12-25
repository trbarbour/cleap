#!/usr/bin/env python3
"""REP29: is there a pair of pieces that only "the result, then one field" tells apart?

A bounded search with a SAT solver, independent of the Lean development. It covers a part of the language:

* an environment of three silent fields: a field is a set of coins, waits for those that aren't known, and is `true`;
* a piece is a decision tree over the three fields and coins of its own, with at most `depth` questions on a path;
* all coins have one place, so what a client sees is the list of alternatives at which each run ends, and the result.

The solver looks for two pieces that agree in the 23 orders that are known to be needed and differ in the result
followed by the field `field`. For silent fields the order of two fields after the result makes no difference. An
answer is checked again by a direct simulation of both pieces; no answer means that there is none within these bounds.

    pip install python-sat
    python3 scripts/rep29/open_orders.py DEPTH FIELD [ENVIRONMENT]
    python3 scripts/rep29/open_orders.py --control

ENVIRONMENT is a list such as "0,1,01": the coins of the three fields. `--control` runs two searches that must
succeed, for orders that are needed, and checks what they find.
"""
from __future__ import annotations

import itertools
import sys
from collections.abc import Iterable, Iterator

from pysat.solvers import Cadical153

Fields = tuple[int, ...]
Order = tuple[Fields, Fields]  # the fields before the result, and those after it
Env = tuple[frozenset[int], ...]
Label = int | str  # a field, "coin", or the result "F" or "T"
Piece = dict[str, Label]  # the label of each node; a node is the word of the answers above it, "0" below a field

COIN = "coin"
RESULTS = ("F", "T")


def words(length: int) -> Iterator[str]:
    return map("".join, itertools.product("01", repeat=length))


def coins(env: Env, fields: Iterable[int]) -> frozenset[int]:
    return frozenset().union(*(env[f] for f in fields))


def most_coins(env: Env, depth: int) -> int:
    """The most coins that a run with at most `depth` questions can take: a field may ask for several at once."""
    return max(len(coins(env, asked)) + depth - size for size in range(min(depth, len(env)) + 1)
        for asked in itertools.combinations(range(len(env)), size))


def orders(n: int) -> list[Order]:
    """The orders of `fields_iff`, with the fields after the result as a set."""
    found: list[Order] = []
    for size in range(n + 1):
        for before in itertools.combinations(range(n), size):
            left = [f for f in range(n) if f not in before]
            for more in range(min(len(left), max(1, len(left) - 1)) + 1):
                found += [(before, after) for after in itertools.combinations(left, more)]
    return found


class Search:
    def __init__(self, env: Env, depth: int) -> None:
        self.env, self.depth, self.n = env, depth, len(env)
        self.solver = Cadical153()
        self.count = 0
        self.nodes = [w for length in range(depth + 1) for w in words(length)]
        self.labels: list[Label] = [*range(self.n), COIN, *RESULTS]
        self.pieces = [self.piece(), self.piece()]

    def var(self) -> int:
        self.count += 1
        return self.count

    def all_of(self, xs: list[int]) -> int:
        x = self.var()
        self.solver.add_clause([x, *(-y for y in xs)])
        for y in xs:
            self.solver.add_clause([-x, y])
        return x

    def any_of(self, xs: list[int]) -> int:
        x = self.var()
        self.solver.add_clause([-x, *xs])
        for y in xs:
            self.solver.add_clause([x, -y])
        return x

    def piece(self) -> tuple[dict[tuple[str, Label], int], dict[tuple[str, int], int]]:
        """The labels of a piece, and which coins of the environment are known at each node."""
        label = {(v, l): self.var() for v in self.nodes for l in self.labels}
        known: dict[tuple[str, int], int] = {}
        for v in self.nodes:
            mine = [label[v, l] for l in self.labels]
            self.solver.add_clause(mine)
            for x, y in itertools.combinations(mine, 2):
                self.solver.add_clause([-x, -y])
            if len(v) == self.depth:
                for l in [*range(self.n), COIN]:
                    self.solver.add_clause([-label[v, l]])
            for c in coins(self.env, range(self.n)):
                above = [] if v == "" else [known[v[:-1], c],
                    *(label[v[:-1], f] for f in range(self.n) if c in self.env[f])]
                known[v, c] = self.any_of(above) if above else self.any_of([])
        return label, known

    def runs(self, which: int, before: Fields, limit: int) -> dict[tuple[str, str], int]:
        """Which words lead to which nodes, when the coins of `before` are known. No run has more than `limit` coins
        (`most_coins`), so the limit excludes no piece."""
        label, known = self.pieces[which]
        had = coins(self.env, before)
        reach: dict[tuple[str, str], int] = {}
        into: dict[tuple[str, str], list[int]] = {("", ""): []}
        todo = [("", "")]
        for word, node in todo:  # grows; a node comes after all the ways into it, by its length
            here = self.any_of(into[word, node]) if node else self.var()
            if not node:
                self.solver.add_clause([here])
            reach[word, node] = here
            if len(node) == self.depth:
                continue
            steps = [(label[node, COIN], b, b) for b in "01"]
            for f in range(self.n):
                asked = sorted(self.env[f] - had)
                for new in itertools.product((False, True), repeat=len(asked)):
                    facts = [label[node, f], *(-known[node, c] if u else known[node, c] for c, u in zip(asked, new))]
                    if node == "" and not all(new):
                        continue
                    if len(word) + sum(new) > limit:
                        self.solver.add_clause([-here, *(-x for x in facts)])
                        continue
                    way = self.all_of(facts)
                    steps += [(way, w, "0") for w in words(sum(new))]
            for way, more, child in steps:
                if len(word) + len(more) > limit:
                    self.solver.add_clause([-here, -way])
                    continue
                key = (word + more, node + child)
                if key not in into:
                    into[key] = []
                    todo.append(key)
                into[key].append(self.all_of([here, way]))
        return reach

    def seen(self, which: int, order: Order, reach: dict[tuple[str, str], int]) -> dict[tuple[str, str], int]:
        """What a client sees: at which words the whole order ends, with which result."""
        label, known = self.pieces[which]
        before, after = order
        asked = sorted(coins(self.env, after) - coins(self.env, before))
        ends: dict[tuple[str, str], list[int]] = {}
        for (word, node), here in reach.items():
            for result in RESULTS:
                for new in itertools.product((False, True), repeat=len(asked)):
                    way = self.all_of([here, label[node, result],
                        *(-known[node, c] if u else known[node, c] for c, u in zip(asked, new))])
                    for more in words(sum(new)):
                        ends.setdefault((word + more, result), []).append(way)
        return {key: self.any_of(ways) for key, ways in ends.items()}

    def differ(self, one: dict[tuple[str, str], int], two: dict[tuple[str, str], int]) -> list[int]:
        return [self.any_of([self.all_of([one[k], -two[k]]), self.all_of([-one[k], two[k]])]) for k in one]

    def solve(self, target: Order, agree: list[Order], limit: int) -> tuple[Piece, Piece] | None:
        for before in sorted({o[0] for o in [*agree, target]}):
            reach = [self.runs(q, before, limit) for q in (0, 1)]
            for order in {o for o in [*agree, target] if o[0] == before}:
                apart = self.differ(*(self.seen(q, order, reach[q]) for q in (0, 1)))
                if order == target:
                    self.solver.add_clause(apart)
                else:
                    for x in apart:
                        self.solver.add_clause([-x])
        if not self.solver.solve():
            return None
        model = {x for x in self.solver.get_model() if x > 0}
        return tuple({v: l for (v, l), x in label.items() if x in model} for label, _ in self.pieces)  # type: ignore


def simulate(env: Env, piece: Piece, order: Order) -> frozenset[tuple[str, str]]:
    """The same observation, by running the piece."""
    before, after = order

    def go(node: str, word: str, have: frozenset[int]) -> Iterator[tuple[str, str]]:
        label = piece[node]
        if label == COIN:
            for b in "01":
                yield from go(node + b, word + b, have)
        elif isinstance(label, int):
            for more in words(len(env[label] - have)):
                yield from go(node + "0", word + more, have | env[label])
        else:
            for more in words(len(coins(env, after) - have)):
                yield word + more, label

    return frozenset(go("", "", coins(env, before)))


def show(piece: Piece, node: str = "") -> str:
    label = piece[node]
    if label == COIN:
        lo, hi = show(piece, node + "0"), show(piece, node + "1")
        return f"coin; {lo}" if lo == hi else f"coin ? ({lo} | {hi})"
    return f"x{label + 1}; {show(piece, node + '0')}" if isinstance(label, int) else label


def search(env: Env, depth: int, target: Order, agree: list[Order]) -> bool:
    found = Search(env, depth).solve(target, agree, most_coins(env, depth))
    names = ["".join(map(str, sorted(f))) for f in env]
    print(f"fields {names}, depth {depth}, only {target}, {len(agree)} other orders:", end=" ")
    if found is None:
        print("none", flush=True)
        return False
    one, two = found
    assert simulate(env, one, target) != simulate(env, two, target)
    assert all(simulate(env, one, o) == simulate(env, two, o) for o in agree)
    print(f"{show(one)}  /  {show(two)}", flush=True)
    return True


def parse(text: str) -> Env:
    return tuple(frozenset(map(int, field)) for field in text.split(","))


def main(args: list[str]) -> None:
    if args == ["--control"]:
        for env, target in ((parse("0,0,0"), ((), ())), (parse("0,1,1"), ((0,), ()))):
            assert search(env, 4, target, [o for o in orders(3) if o != target])
        return
    depth, field = int(args[0]), int(args[1]) - 1
    env = parse(args[2]) if len(args) > 2 else parse("0,1,2")
    needed = [o for o in orders(3) if not (o[0] == () and len(o[1]) == 1)]
    search(env, depth, ((), (field,)), needed)


if __name__ == "__main__":
    main(sys.argv[1:])
