#!/usr/bin/env python3
"""Step REP80: do nine tests decide two fields? A second reading, and a search where the proof doesn't apply.

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP80.md. The theorems are in Cleap/Bridge/REP80*.lean and
Cleap/Tests/REP80Decide.lean. This program shares no code with them. It reads programs with scripts/rep42/uses.py,
and takes its small pieces from scripts/rep70/two.py. A client is a word: `0` and `1` ask for the fields, `y` runs the
piece.

1. For each of the nine tests, two programs that only this one tells apart, among the nine.
2. The theorem needs that some run of `x1` leaves a choice in `x2`. Here the environments are searched where none
   does, and `x2` waits at the start: all small pieces, for a pair that agrees in the nine tests but not in all.
3. With the package python-sat, larger pieces of three such environments: a solver looks for the two pieces at once.
   Each has `depth` tosses of its own on a way at most, and asks for any fields before, between and after them. All
   values are the same, so only the tosses are seen. Without `yy` the solver finds pairs, and uses.py confirms them.

2 and 3 can refute the remaining lemma, and prove nothing for all programs.

    python3 scripts/rep80/settled.py [--depth N]     about a minute; `--depth 6` about three minutes more
"""
from __future__ import annotations

import argparse
import itertools
import sys
from pathlib import Path
from typing import Callable, Dict, Final, FrozenSet, List, Optional, Sequence, Set, Tuple

for step in ("rep42", "rep70"):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / step))
from two import C, F, T, W, Env, Program, apart, coins, fields, missed, pieces, then  # noqa: E402
from uses import Field, Piece  # noqa: E402

NINE: Final[List[str]] = ["0", "1", "01", "10y", "0y", "0y1", "1y0", "y01", "yy"]
Address = Tuple[int, ...]


# 1. Pairs that one of the nine tells apart.

X: Final[Field] = (0, F, T)
X1: Final[Field] = (1, F, T)
W1: Final[Field] = (1, T, T)
W3: Final[Field] = (3, T, T)
ONLY: Final[Dict[str, Tuple[Program, Program]]] = {
    "0": (((T, W), then(1, T)), ((W, W), then(1, T))),
    "1": (((W, T), then(0, T)), ((W, W), then(0, T))),
    "01": (((W, coins((0, 1, 2), 1)), then(0, then(C, (1, F, T)))),
           ((W, coins((1, 2, 0), 2)), then(0, (1, then(C, F), then(C, T))))),
    "10y": (((coins((0, 1, 2), 1), (0, W3, W3)), then(1, then(C, (0, F, T)))),
            ((coins((1, 2, 0), 2), (0, W3, W3)), then(1, (0, then(C, F), then(C, T))))),
    "0y": (((W, W1), then(0, F)), ((W, W1), then(1, F))),
    "0y1": (((W, X1), then(0, then(1, then(C, F)))), ((W, X1), then(C, then(1, then(0, F))))),
    "1y0": (((X, W1), then(1, then(0, then(C, F)))), ((X, W1), then(C, then(0, then(1, F))))),
    "y01": (((X, X1), then(0, then(1, F))), ((X, X1), then(1, then(0, F)))),
    "yy": (((X, X1), F), ((X, X1), then(0, F))),
}


# 2. Environments in which x1 settles x2.

def ends(f: Field, known: Dict[int, int]) -> List[Dict[int, int]]:
    """What is known after a field."""
    if isinstance(f, bool):
        return [known]
    coin, no, yes = f
    if coin in known:
        return ends(yes if known[coin] else no, known)
    return ends(no, {**known, coin: 0}) + ends(yes, {**known, coin: 1})


def settled(env: Env) -> bool:
    """`x2` waits at the start, and not after `x1`."""
    return ends(env[1], {}) != [{}] and all(ends(env[1], k) == [k] for k in ends(env[0], {}))


# 3. A solver looks for two pieces.

Look = Optional[Tuple[int, "Look", "Look"]]  # a field whose value isn't seen; None has ended
State = Tuple[Look, Look]
Ends = Dict[Address, Dict[State, int]]
End: Final[Look] = None


def after_coin(f: Look, coin: int, side: int) -> Look:
    if f is None:
        return None
    if f[0] == coin:
        return after_coin(f[1 + side], coin, side)
    return (f[0], after_coin(f[1], coin, side), after_coin(f[2], coin, side))


def ask(s: State, field: int) -> List[Tuple[Address, State]]:
    """The tree of a field: each end with its address."""
    f = s[field]
    if f is None:
        return [((), s)]
    return [((side,) + at, end) for side in (0, 1)
            for at, end in ask((after_coin(s[0], f[0], side), after_coin(s[1], f[0], side)), field)]


class Search:
    """Two pieces as Boolean variables. Every node of a piece is named by its own tosses so far."""

    def __init__(self, start: State, depth: int, tests: FrozenSet[str]) -> None:
        from pysat.solvers import Solver
        self.solver = Solver("cadical153")
        self.used = 0
        self.start, self.depth = start, depth
        nodes = [p for d in range(depth + 1) for p in itertools.product((0, 1), repeat=d)]
        self.leaf = {p: self.new() for p in nodes}  # one for both: by `0y` they toss alike, since `x1` settles all
        self.asked = [{(p, f): self.new() for p in nodes for f in (0, 1)} for _ in (0, 1)]
        self.first = [{p: self.new() for p in nodes} for _ in (0, 1)]  # if both are asked for here, `x1` first
        for p in nodes:
            if len(p) == depth:
                self.add([self.leaf[p]])
            for t, f in itertools.product((0, 1), (0, 1)):
                if p:
                    self.add([-self.asked[t][p[:-1], f], self.asked[t][p, f]])
        self.runs: Dict[Tuple[int, State], Ends] = {}
        self.seen: Dict[Tuple[int, State, Tuple[int, ...]], Dict[Address, int]] = {}
        self.alike: Dict[Tuple[int, State, Address, State], int] = {}
        for _, s in ask(start, 0):
            if "0y" in tests:
                self.same(s, ())
            if "0y1" in tests:
                self.same(s, (1,))
        for _, s in ask(start, 1):
            if "1y0" in tests:
                self.same(s, (0,))
        if "y01" in tests:
            self.same(start, (0, 1))
        if "yy" in tests:
            self.rerun()
        self.add([-self.equal(self.shown(0, start, ()), self.shown(1, start, ()))])

    def new(self) -> int:
        self.used += 1
        return self.used

    def add(self, clause: List[int]) -> None:
        self.solver.add_clause(clause)

    def all_of(self, parts: List[int]) -> int:
        x = self.new()
        for y in parts:
            self.add([-x, y])
        self.add([x] + [-y for y in parts])
        return x

    def any_of(self, parts: List[int]) -> int:
        return parts[0] if len(parts) == 1 else -self.all_of([-y for y in parts])

    def run(self, t: int, start: State) -> Ends:
        """Where the piece `t` can end, each time with the condition."""
        if (t, start) in self.runs:
            return self.runs[t, start]
        found: Dict[Address, Dict[State, List[int]]] = {}
        asked = self.asked[t]

        def walk(x: int, at: Address, s: State, field: int, go: Callable[[int, Address, State], None]) -> None:
            for more, end in ask(s, field):
                go(x, at + more, end)

        def node(x: int, at: Address, p: Address, s: State) -> None:
            def toss(y: int, at2: Address, s2: State) -> None:
                found.setdefault(at2, {}).setdefault(s2, []).append(self.all_of([y, self.leaf[p]]))
                if len(p) < self.depth:
                    on = self.all_of([y, -self.leaf[p]])
                    for side in (0, 1):
                        node(on, at2 + (side,), p + (side,), s2)

            open_ = [f for f in (0, 1) if s[f] is not None]
            for some in itertools.product((False, True), repeat=len(open_)):
                want = [f for f, w in zip(open_, some) if w]
                case = [x] + [asked[p, f] if w else -asked[p, f] for f, w in zip(open_, some)]
                if not want:
                    toss(self.all_of(case), at, s)
                elif len(want) == 1:
                    walk(self.all_of(case), at, s, want[0], toss)
                else:
                    for f in (0, 1):
                        y = self.all_of(case + [self.first[t][p] if f == 0 else -self.first[t][p]])
                        walk(y, at, s, f, lambda z, a, u, g=1 - f: walk(z, a, u, g, toss))

        true = self.new()
        self.add([true])
        node(true, (), (), start)
        self.runs[t, start] = {at: {s: self.any_of(xs) for s, xs in m.items()} for at, m in found.items()}
        return self.runs[t, start]

    def shown(self, t: int, start: State, tail: Tuple[int, ...]) -> Dict[Address, int]:
        """The addresses of the ends of a run and then the fields `tail`."""
        key = (t, start, tail)
        if key not in self.seen:
            found: Dict[Address, List[int]] = {}
            for at, m in self.run(t, start).items():
                for s, x in m.items():
                    tree: List[Tuple[Address, State]] = [((), s)]
                    for f in tail:
                        tree = [(a + b, v) for a, u in tree for b, v in ask(u, f)]
                    for a, _ in tree:
                        found.setdefault(at + a, []).append(x)
            self.seen[key] = {at: self.any_of(xs) for at, xs in found.items()}
        return self.seen[key]

    def equal(self, a: Dict[Address, int], b: Dict[Address, int]) -> int:
        """A variable that is true exactly if the two trees are equal."""
        parts: List[int] = []
        for at in sorted(set(a) | set(b)):
            x, y = a.get(at), b.get(at)
            if x is None or y is None:
                parts.append(-(x or y or 0))
            else:
                parts.append(self.all_of([-self.all_of([x, -y]), -self.all_of([-x, y])]))
        return self.all_of(parts)

    def same(self, start: State, tail: Tuple[int, ...]) -> None:
        self.add([self.equal(self.shown(0, start, tail), self.shown(1, start, tail))])

    def rerun(self) -> None:
        """`yy`: where one piece ends, its second run is what the other one has left, with its second run."""
        for t in (0, 1):
            for at, m in self.run(t, self.start).items():
                for to, n in self.run(1 - t, self.start).items():
                    if to[:len(at)] == at:
                        for (s, x), (u, y) in itertools.product(m.items(), n.items()):
                            self.add([-x, -y, self.goes_on(t, s, to[len(at):], u)])

    def goes_on(self, t: int, s: State, at: Address, u: State) -> int:
        key = (t, s, at, u)
        if key not in self.alike:
            below = {a[len(at):]: x for a, x in self.shown(t, s, ()).items() if a[:len(at)] == at}
            self.alike[key] = self.equal(below, self.shown(1 - t, u, ()))
        return self.alike[key]

    def solve(self) -> Optional[Tuple[Piece, Piece]]:
        found = self.solver.solve()
        true: Set[int] = {x for x in self.solver.get_model() if x > 0} if found else set()
        self.solver.delete()

        def build(t: int, p: Address, had: FrozenSet[int]) -> Piece:
            now = [f for f in (0, 1) if self.asked[t][p, f] in true and f not in had]
            if len(now) == 2 and self.first[t][p] not in true:
                now.reverse()
            later = had | set(now)
            piece: Piece = F if self.leaf[p] in true else (C, build(t, p + (0,), later), build(t, p + (1,), later))
            for f in reversed(now):
                piece = then(f, piece)
            return piece

        return (build(0, (), frozenset()), build(1, (), frozenset())) if found else None


def look(coin: int, no: Look = End, yes: Look = End) -> Look:
    return (coin, no, yes)


def as_field(f: Look) -> Field:
    return F if f is None else (f[0], as_field(f[1]), as_field(f[2]))


#: Environments in which `x1` settles `x2`. In the second and the third one `x1` asks for more on every way.
SETTLED: Final[Dict[str, State]] = {
    "one coin more": (look(0, look(1), look(1)), look(0)),
    "one side": (look(0, look(2), look(1)), look(0, End, look(1))),
    "two levels": (look(0, look(1, look(4), look(2)), look(1, look(3), look(5))),
                   look(0, look(1, End, look(2)), look(1, look(3), End))),
}


def solve_all(depth: int) -> None:
    in_one = frozenset(["0y", "0y1", "1y0", "y01", "yy"])
    controls = 0
    for name, state in SETTLED.items():
        env = (as_field(state[0]), as_field(state[1]))
        assert settled(env), name
        top = depth if name != "two levels" else depth - 1
        for d in range(1, top + 1):
            assert Search(state, d, in_one).solve() is None, (name, d)
        for test in sorted(in_one):
            found = Search(state, 3, in_one - {test}).solve()
            if found:
                p, q = found
                told = apart((env, p), (env, q), sorted(in_one) + ["y"])
                assert told == {test, "y"}, (name, test, p, q, told)
                controls += 1
        print(f"{name}: no pair of pieces with at most {top} tosses on a way", flush=True)
    assert controls > 0
    print(f"{controls} controls: with a test left out the solver finds a pair, and uses.py confirms it")


def main(argv: Sequence[str]) -> None:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--depth", type=int, default=4)
    depth = parser.parse_args(argv).depth

    for test in NINE:
        assert apart(*ONLY[test], NINE) == {test}, (test, apart(*ONLY[test], NINE))
    print("nine pairs: each of the nine tests is the only one that tells some two programs apart")

    envs = [(a, b) for a in fields(2) for b in fields(2) if settled((a, b))]
    ps = pieces(4)
    words = NINE + ["y", "1y"]
    for e in envs:
        assert missed(((e, p) for p in ps), NINE, words) is None, e
    print(f"{len(envs)} environments in which x1 settles x2, {len(ps)} pieces: none missed by the nine", flush=True)

    try:
        import pysat  # noqa: F401
    except ImportError:
        print("no package python-sat: the search with a solver is left out")
        return
    solve_all(depth)


if __name__ == "__main__":
    main(sys.argv[1:])
