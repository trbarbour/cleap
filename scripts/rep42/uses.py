#!/usr/bin/env python3
"""Step REP42: a shared result demanded again, and a piece run again (doc/reports/REPORT-REP42.md).

A second reading of the claims, which shares no code with Lean. All coins have one label, so what a client shows is a
tree: a node for each coin that waits, and at the leaves the bits that the client got. Two pieces agree under a client
exactly if the two trees are equal.

A client is a word: `y` runs the piece, a digit asks for that field. `Y` asks for a shared result, which only its first
demand computes.

    python3 scripts/rep42/uses.py            the committed sizes, about 40 seconds
    python3 scripts/rep42/uses.py --small    a few seconds

Every claim is an assertion. What no assertion states is printed as an observation of a finite search.
"""

import argparse
import itertools
from typing import Callable, Dict, Iterable, List, Optional, Tuple, Union

# A field: a bit, or (coin, tree for false, tree for true). Fields may share coins.
Field = Union[bool, Tuple[int, "Field", "Field"]]
# A piece: a bit, or ("coin", ...) with a coin of its own, or (field number, ...).
Piece = Union[bool, Tuple[Union[str, int], "Piece", "Piece"]]
State = Dict[int, int]


class Trees:
    """Trees with one number for each, so that equality is equality of numbers."""

    def __init__(self) -> None:
        self.ids: Dict[tuple, int] = {}

    def make(self, *node: object) -> int:
        return self.ids.setdefault(node, len(self.ids))


def show(trees: Trees, env: Tuple[Field, ...], piece: Piece, client: str) -> int:
    """The tree of a client."""

    def ask(field: Field, state: State, then: Callable[[bool, State], int]) -> int:
        while not isinstance(field, bool):
            coin, no, yes = field
            if coin not in state:
                return trees.make("coin", ask(no, {**state, coin: 0}, then), ask(yes, {**state, coin: 1}, then))
            field = yes if state[coin] else no
        return then(field, state)

    def go(p: Piece, state: State, then: Callable[[bool, State], int]) -> int:
        if isinstance(p, bool):
            return then(p, state)
        head, no, yes = p
        if head == "coin":
            return trees.make("coin", go(no, state, then), go(yes, state, then))
        assert isinstance(head, int)
        return ask(env[head], state, lambda v, s: go(yes if v else no, s, then))

    def step(at: int, state: State, got: Tuple[bool, ...], shared: Optional[bool]) -> int:
        if at == len(client):
            return trees.make("end", got)
        what = client[at]
        if what == "y":
            return go(piece, state, lambda v, s: step(at + 1, s, got + (v,), shared))
        if what == "Y":
            if shared is not None:
                return step(at + 1, state, got + (shared,), shared)
            return go(piece, state, lambda v, s: step(at + 1, s, got + (v,), v))
        return ask(env[int(what)], state, lambda v, s: step(at + 1, s, got + (v,), shared))

    return step(0, {}, (), None)


def pieces(size: int, fields: int, bits: Iterable[bool]) -> List[Piece]:
    """All pieces with at most `size` questions; no field is asked for twice on a path."""
    table: Dict[Tuple[int, frozenset], List[Piece]] = {}
    bits = list(bits)

    def of(n: int, asked: frozenset) -> List[Piece]:
        if (n, asked) not in table:
            out: List[Piece] = list(bits) if n == 0 else []
            for i in range(n):
                out += [("coin", a, b) for a in of(i, asked) for b in of(n - 1 - i, asked)]
                for f in range(fields):
                    if f not in asked:
                        later = asked | {f}
                        out += [(f, a, b) for a in of(i, later) for b in of(n - 1 - i, later)]
            table[n, asked] = out
        return table[n, asked]

    return [p for n in range(size + 1) for p in of(n, frozenset())]


F, T = False, True
ONE: List[Tuple[Field]] = [(f,) for f in [
    (0, F, T), (0, F, F), (0, (1, F, F), (1, F, F)), (0, F, (1, F, T)), (0, F, (1, T, F)), (0, (1, F, T), (1, T, F)),
    (0, T, (1, F, F)), (0, F, (1, F, F)), (0, (1, F, T), (1, F, T)), (0, (1, F, T), F)]]
TWO: List[Tuple[Field, Field]] = [
    ((0, F, T), (1, F, T)), ((0, T, T), (1, T, T)), ((0, F, T), (0, F, F)), ((0, F, T), (0, F, T)),
    ((0, F, T), (0, (1, F, T), T)), ((0, F, (1, F, F)), (1, F, T)), ((0, F, F), (0, F, (1, F, T)))]
CLIENTS = ["y", "0y", "y0", "yy", "yy0", "y0y", "0yy", "yyy"]


def shared_orders(fields: int) -> List[str]:
    """Every order of some fields and the shared result."""
    names = [str(f) for f in range(fields)] + ["Y"]
    return ["".join(o) for n in range(1, fields + 2) for o in itertools.permutations(names, n)]


def check_all_clients(envs: List[tuple], ps: List[Piece], longest: int) -> int:
    """Pieces that agree under all shared orders agree under every client that runs the piece again."""
    fields = len(envs[0])
    names = ["y"] + [str(f) for f in range(fields)]
    words = ["".join(w) for n in range(1, longest + 1) for w in itertools.product(names, repeat=n) if w.count("y") > 1]
    couples = 0
    for env in envs:
        trees = Trees()
        groups: Dict[tuple, List[Piece]] = {}
        for p in ps:
            groups.setdefault(tuple(show(trees, env, p, o) for o in shared_orders(fields)), []).append(p)
        for group in groups.values():
            if len(group) > 1:
                couples += len(group) - 1
                for w in words:
                    assert len({show(trees, env, p, w) for p in group}) == 1, (env, w)
    return couples


def separations(envs: List[tuple], ps: List[Piece], found: Dict[Tuple[tuple, str], tuple]) -> None:
    """For sets of at most two clients: another client that tells apart what they don't."""
    for env in envs:
        trees = Trees()
        seen = [(p, {c: show(trees, env, p, c) for c in CLIENTS}) for p in ps]
        for r in (1, 2):
            for given in itertools.combinations(CLIENTS, r):
                first: Dict[tuple, tuple] = {}
                for p, s in seen:
                    q, t = first.setdefault(tuple(s[c] for c in given), (p, s))
                    for c in CLIENTS:
                        if s[c] != t[c]:
                            found.setdefault((given, c), (env[0], q, p))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--small", action="store_true")
    small = parser.parse_args().small

    # The pieces of Cleap/Tests/REP42Twice.lean.
    trees = Trees()
    coin, drops = ("coin", F, T), ("coin", F, F)
    x, reads = (0, F, T), (0, F, F)
    toss, tosses = ONE[0], ONE[2]
    same = lambda env, p, q, c: show(trees, env, p, c) == show(trees, env, q, c)
    assert same(toss, x, coin, "YY") and not same(toss, x, coin, "yy")
    assert same(tosses, drops, reads, "yy") and not same(tosses, drops, reads, "YY")
    print("neither single test implies the other: ok")

    one = pieces(3 if small else 4, 1, [F, T])
    for env in ONE:
        t = Trees()
        by_once, by_twice = {}, {}
        for p in one:
            a, b = show(t, env, p, "Y"), show(t, env, p, "YY")
            assert by_once.setdefault(a, b) == b and by_twice.setdefault(b, a) == a
    print(f"a shared result, demanded twice, says what it says once: {len(one)} pieces, {len(ONE)} environments")

    n = check_all_clients(ONE, one, 4)
    print(f"one field: {n} couples agree in the shared orders, and under every client with 2 to 4 runs or reads")
    two = pieces(2 if small else 3, 2, [F, T])
    n = check_all_clients(TWO, two, 4)
    print(f"two fields: {n} couples of {len(two)} pieces, {len(TWO)} environments, the same")

    found: Dict[Tuple[tuple, str], tuple] = {}
    separations(ONE, one, found)
    separations(ONE, pieces(4 if small else 6, 1, [F]), found)
    for c in ("y", "0y", "y0"):
        assert (("yy",), c) in found and ((c,), "yy") in found
    assert (("y", "0y"), "yy") in found and (("0y", "y0"), "yy") in found and (("0y", "yy"), "y0") in found
    print("\nObserved, not proved: what the search found no couple against, for one field x")
    for r in (1, 2):
        for given in itertools.combinations(CLIENTS, r):
            kept = [c for c in CLIENTS if c not in given and (given, c) not in found]
            print("  " + " and ".join(given).replace("0", "x").ljust(12), "->", ", ".join(kept).replace("0", "x") or "nothing")


if __name__ == "__main__":
    main()
