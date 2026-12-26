#!/usr/bin/env python3
"""Step REP70: two fields and two environments, which tests decide.

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP70.md. The theorems are in Cleap/Bridge/REP70Count.lean,
REP70Order.lean, REP70Few.lean and Cleap/Tests/REP70Two.lean, REP70Reruns.lean. This program shares no code with them.
It uses the trees of scripts/rep42/uses.py, where two programs agree under a client exactly if they have the same tree.

A program is an environment of two bits and a piece. A client is a word: `0` and `1` ask for the fields, `Y` for the
shared result, and `y` runs the piece. Every claim is an assertion.

1. The fourteen pairs of the theorems, and exactly which words tell them apart.
2. From these pairs alone: the fewest words are ten of the 15 with `Y`, and nine of the 34 with at most two runs.
3. A search in small programs. It can refute that a set of tests decides, and prove nothing. It tries the six sets of
   the theorem, for two environments, and six words in one environment, two of them runs, which is the open question.
   A control shows that the search does find pairs when a test is missing.

    python3 scripts/rep70/two.py     about a minute
"""
from __future__ import annotations

import itertools
import sys
from pathlib import Path
from typing import Dict, Final, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep42"))
from uses import Field, Piece, Trees, show  # noqa: E402

Env = Tuple[Field, Field]
Program = Tuple[Env, Piece]
F, T, C = False, True, "coin"

SHARED: Final[List[str]] = ["".join(w) for n in (1, 2, 3) for w in itertools.permutations("01Y", n)]
RUNS: Final[List[str]] = sorted({"".join(w) for n in (1, 2, 3, 4) for w in itertools.permutations("01yy", n)})


def then(head: object, rest: Piece) -> Piece:
    """Ask, ignore the answer, and go on."""
    return (head, rest, rest)


def coins(order: Sequence[int], seen: int) -> Field:
    """Wait for all these coins, and show the coin `seen`."""
    def go(i: int, state: Dict[int, bool]) -> Field:
        if i == len(order):
            return state[seen]
        return (order[i], go(i + 1, {**state, order[i]: F}), go(i + 1, {**state, order[i]: T}))
    return go(0, {})


def mirror(p: Program) -> Program:
    """The two fields in the other places."""
    def turn(q: Piece) -> Piece:
        if isinstance(q, bool):
            return q
        head = 1 - q[0] if isinstance(q[0], int) else q[0]
        return (head, turn(q[1]), turn(q[2]))
    return (p[0][1], p[0][0]), turn(p[1])


def shows(head: object) -> Piece:
    """A coin that is the result, and then `head`, ignored."""
    return (C, then(head, F), then(head, T))


W: Final[Field] = (0, T, T)
W1: Final[Field] = (1, T, T)
X: Final[Field] = (0, F, T)
PAIRS: Final[List[Tuple[Set[str], bool, Program, Program]]] = [
    ({"0"}, True, ((T, W), then(1, T)), ((W, W), then(1, T))),
    ({"01", "10"}, False, ((W, W), then(0, then(C, T))), ((W, W1), then(0, then(1, T)))),
    ({"10", "10Y"}, True, ((coins((0, 1, 2), 1), W), then(1, then(C, (0, F, T)))),
     ((coins((1, 2, 0), 2), W), then(1, (0, then(C, F), then(C, T))))),
    ({"Y"}, False, ((X, X), then(0, F)), ((X, X), F)),
    ({"Y1", "Y01", "Y10"}, True, ((W, X), then(0, then(C, F))), ((W, X), then(C, then(0, F)))),
    ({"0Y1"}, True, ((W, (1, F, T)), then(0, then(1, then(C, F)))), ((W, (1, F, T)), then(C, then(1, then(0, F))))),
    ({"0Y"}, True, ((W, then(1, W)), then(C, (C, then(0, F), then(1, F)))),
     ((W, then(1, W)), then(0, (C, then(C, F), then(1, then(C, F)))))),
    ({"01Y", "10Y"}, False,
     ((W, W1), then(0, (C, then(C, then(C, shows(1))), then(C, then(1, shows(C)))))),
     ((W, W1), then(C, (C, then(C, then(0, shows(1))), then(0, then(1, shows(C))))))),
    ({"0Y", "Y0", "1Y", "Y1"}, False, ((W, W1), then(0, F)), ((W, W1), then(1, F))),
]


def apart(p: Program, q: Program, words: Iterable[str]) -> FrozenSet[str]:
    """The words that tell the two programs apart."""
    trees = Trees()
    return frozenset(w for w in words if show(trees, p[0], p[1], w) != show(trees, q[0], q[1], w))


def fewest(groups: Sequence[FrozenSet[str]]) -> Tuple[int, Set[FrozenSet[str]]]:
    """The least number of words that hit every group, and all such sets."""
    for size in itertools.count(1):
        found: Set[FrozenSet[str]] = set()

        def go(left: List[FrozenSet[str]], chosen: FrozenSet[str]) -> None:
            if not left:
                found.add(chosen)
            elif len(chosen) < size:
                for w in min(left, key=len):
                    go([g for g in left if w not in g], chosen | {w})

        go(list(groups), frozenset())
        if found:
            return size, found
    raise AssertionError


def the_pairs() -> List[Tuple[Program, Program]]:
    out: List[Tuple[Program, Program]] = []
    swap = str.maketrans("01", "10")
    for words, both_ways, p, q in PAIRS:
        assert apart(p, q, SHARED) == words, words
        out.append((p, q))
        if both_ways:
            assert apart(mirror(p), mirror(q), SHARED) == {w.translate(swap) for w in words}, words
            out.append((mirror(p), mirror(q)))
    return out


def six() -> List[FrozenSet[str]]:
    """The six sets of the theorem."""
    base = {"0", "1", "Y", "0Y", "0Y1", "1Y", "1Y0"}
    return [frozenset(base | full | tail) for full in ({"01", "10Y"}, {"10", "01Y"})
            for tail in ({"Y01"}, {"Y10"}, {"Y0", "Y1"})]


def fields(size: int) -> List[Field]:
    """Fields with at most `size` tosses of two coins, no coin twice on a way."""
    def of(n: int, used: FrozenSet[int]) -> List[Field]:
        if n == 0:
            return [F, T]
        return [(c, a, b) for c in (0, 1) if c not in used for i in range(n)
                for a in of(i, used | {c}) for b in of(n - 1 - i, used | {c})]
    return [f for n in range(size + 1) for f in of(n, frozenset())]


def pieces(size: int) -> List[Piece]:
    """Pieces with `false` as the only result. A question whose answer is ignored counts once, with all after it."""
    table: Dict[Tuple[int, FrozenSet[object]], List[Piece]] = {}

    def of(n: int, asked: FrozenSet[object]) -> List[Piece]:
        if (n, asked) not in table:
            out: List[Piece] = [F] if n == 0 else []
            for h in (C, 0, 1):
                if n == 0 or h in asked:
                    continue
                later = asked if h == C else asked | {h}
                out += [then(h, p) for p in of(n - 1, later)]
                out += [(h, a, b) for i in range(n) for a in of(i, later) for b in of(n - 1 - i, later) if a != b]
            table[n, asked] = out
        return table[n, asked]

    return [p for n in range(size + 1) for p in of(n, frozenset())]


def missed(programs: Iterable[Program], tests: Sequence[str], words: Sequence[str]) -> Optional[Tuple[Program, Program]]:
    """Two of these programs that agree in the tests, and not in all words."""
    trees = Trees()
    seen: Dict[Tuple[int, ...], Tuple[Program, Tuple[int, ...]]] = {}
    for env, piece in programs:
        all_ = tuple(show(trees, env, piece, w) for w in words)
        first, other = seen.setdefault(tuple(show(trees, env, piece, t) for t in tests), ((env, piece), all_))
        if other != all_:
            return first, (env, piece)
    return None


def main() -> None:
    pairs = the_pairs()
    assert len(SHARED) == 15 and len(RUNS) == 34 and len(pairs) == 14
    size, sets = fewest([apart(p, q, SHARED) for p, q in pairs])
    assert size == 10 and sets == {s for s in six() if len(s) == 10} and len(sets) == 4
    runs = [apart(p, q, RUNS) for p, q in pairs]
    size, _ = fewest(runs)
    nine = {"0", "1", "01", "10y", "0y", "0y1", "1y0", "y01", "yy"}
    assert size == 9 and all(g & nine for g in runs)
    print("14 pairs; from them: at least ten of 15 tests, and nine of 34 with at most two runs")

    # Two environments: small programs of both kinds.
    small = [(a, b) for a in fields(2) for b in fields(1)] + [(a, b) for a in fields(1) for b in fields(2)]
    programs = [(e, p) for e in small for p in pieces(2)]
    for s in six():
        assert missed(programs, sorted(s), SHARED) is None, s
    assert missed(programs, sorted(six()[0] - {"0"}), SHARED) is not None
    print(f"{len(programs)} programs, {len(small)} environments: none missed by one of the six sets")

    # One environment: the open question.
    one = ["yy", "y01", "0y1", "1y0", "01y", "0y"]
    envs: List[Env] = [(W, W1), (W, then(1, W)), (then(1, W), W), (W, X), (X, W), (X, X), (X, (1, F, T)), (W, W)]
    ps = pieces(5)
    singles = [w for w in RUNS if w.count("y") == 1]
    for e in envs:
        assert missed(((e, p) for p in ps), one, singles) is None, e
    control = missed(((envs[2], p) for p in ps), [t for t in one if t != "yy"] + ["y"], singles)
    control = control or missed(((envs[1], p) for p in ps), [t for t in one if t != "yy"] + ["y"], singles)
    assert control is not None
    print(f"{len(ps)} pieces in each of {len(envs)} environments: none missed by {' '.join(one)}")


if __name__ == "__main__":
    main()
