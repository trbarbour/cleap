#!/usr/bin/env python3
"""Step REP225: is there a program `prog₃ M t q` with two pieces that agree on nine tests and differ in `y` or `2y`?

    python3 scripts/rep225/pairs.py 3 3 2 3     marks, parts and rests with at most 3, 3 and 2 ends, up to 3 tosses on a way
    python3 scripts/rep225/pairs.py 2 2 2 3 --without-yy    a control: without the ninth test the solver has to find pairs

This is step REP132's search (scripts/rep132/search.py) for step REP212's programs. There `x1` first asks for the part, and so its form isn't
that of `x2` with the rest behind it. Here a piece may also read `x1` without `x2` before it. Both fields always show `false`, and all
choices are at one place. The search leaves out what the pieces give, so `none` holds for all pieces with so many tosses on a way.
It is no proof for longer pieces or larger programs, and Lean doesn't check it. scripts/rep225/brute.py checks small cases on its own.
"""
import argparse
import importlib.util
import itertools
import multiprocessing
import sys
import time
from pathlib import Path
from typing import Callable, Iterator, Optional, Union

spec = importlib.util.spec_from_file_location("search", Path(__file__).resolve().parents[1] / "rep132" / "search.py")
assert spec is not None and spec.loader is not None
search = importlib.util.module_from_spec(spec)
sys.modules["search"] = search
spec.loader.exec_module(search)
START, Table = search.START, search.Table
below, ends, nodes = search.below, search.ends, search.nodes
# The form of a tree of choices: `None` is an end.
Form = Optional[tuple["Form", "Form"]]
# What a run knows: nothing, or `x2` and the form that is left of `x1`.
State = Union[str, Form]
Side = int
Position = str
Env = tuple[Form, Form, tuple[Form, ...]]


def trees(n: int, leaves: tuple[object, ...]) -> Iterator[object]:
    """All trees with n ends."""
    if n == 1:
        yield from leaves
    for k in range(1, n):
        for left in trees(k, leaves):
            for right in trees(n - k, leaves):
                yield left, right


def graft(tree: object, f: Callable[[object], object]) -> object:
    return (graft(tree[0], f), graft(tree[1], f)) if isinstance(tree, tuple) else f(tree)


def environment(m: object, t: object, q: Form) -> Env:
    """The form of `x1` from the start, that of `x2`, and what each run of `x2` leaves of `x1`."""
    first = graft(t, lambda waits: graft(m, lambda _: q if waits else None))
    rests: list[Form] = []

    def end(waits: bool, mark: bool) -> Form:
        if waits and not mark:
            rests.extend([None] * len(list(ends(q))))
            return q
        rests.append(q if waits else None)
        return None
    return first, graft(m, lambda mark: graft(t, lambda waits: end(waits, mark))), tuple(rests)


class Search(search.Search):  # type: ignore[misc,name-defined]
    """Step REP132's clauses with three changes: the form of `x1` from the start is given, a piece may read `x1` from the start and not `x2`
    before it, and the two pieces differ from any state that a run of `x2` leaves, not only from the start (the test `2y`)."""

    def __init__(self, first: Form, second: Form, rests: tuple[Form, ...], depth: int, twice: bool) -> None:
        self.count, self.solver = 0, search.Cadical153()
        self.second, self.rests, self.depth = second, rests, depth
        self.first = first
        words = ["".join(w) for n in range(depth + 1) for w in itertools.product("01", repeat=n)]
        # The two pieces toss at the same own positions, since the tests with both fields known show their form.
        self.toss = {w: self.new() for w in words}
        # Before the toss or end at an own position, each piece has read `x1`, has read `x2`.
        self.read = [({w: self.new() for w in words}, {w: self.new() for w in words}) for _ in (0, 1)]
        for w in words:
            if len(w) == depth:
                self.add(-self.toss[w])
            if w:
                self.add(-self.toss[w], self.toss[w[:-1]])
            for one, two in self.read:
                # `x1` settles `x2`, so that a piece which reads both reads `x2` first.
                if w:
                    self.add(-one[w[:-1]], one[w])
                    self.add(-two[w[:-1]], two[w])
        self.states: list[State] = [START, *sorted({x for x in rests if x is not None}, key=str), None]
        self.table = {(p, q): self.runs(p, q) for p in (0, 1) for q in self.states}
        self.same_: dict[tuple[Side, State, Position, State], int] = {}
        for p in (0, 1):
            for q in self.states[:-1]:
                self.agree(p, q, twice)
        # The pieces differ: one ends where the other one goes on. The two pieces may be exchanged.
        apart = []
        for q in self.states[:-1]:
            for (z, _), y in self.table[0, q].end.items():
                if z in self.table[1, q].choice:
                    a = self.new()
                    self.add(-a, y)
                    self.add(-a, self.table[1, q].choice[z])
                    apart.append(a)
        self.add(*apart)

    def runs(self, p: Side, start: State) -> Table:
        """The runs of the piece `p` from a state."""
        one, two = self.read[p]
        table = Table()
        here: dict[tuple[Position, Position, State], int] = {}
        done: dict[tuple[Position, Position, State], int] = {}
        todo: list[tuple[Position, Position, State]] = []

        def go(given: list[int], key: tuple[Position, Position, State]) -> None:
            if key not in here:
                here[key] = self.new()
                todo.append(key)
            self.add(*(-x for x in given), here[key])

        def choice(z: Position) -> int:
            if z not in table.choice:
                table.choice[z] = self.new()
            return table.choice[z]

        def finish(given: list[int], z: Position, w: Position, q: State) -> None:
            """The piece has read all it reads before its own position `w`, and tosses or ends."""
            if (z, w, q) not in done:
                f = done[z, w, q] = self.new()
                if (z, q) not in table.end:
                    table.end[z, q] = self.new()
                self.add(-f, self.toss[w], table.end[z, q])
                self.add(-f, -self.toss[w], choice(z))
                if len(w) < self.depth:
                    for side in "01":
                        go([f, self.toss[w]], (z + side, w + side, q))
            self.add(*(-x for x in given), done[z, w, q])

        def asks(given: list[int], z: Position, form: Form) -> None:
            for at in nodes(form):
                self.add(*(-x for x in given), choice(z + at))

        def finish_first(k: int, z: Position, w: Position) -> None:
            asks([k, one[w], -two[w]], z, self.first)
            for at in ends(self.first):
                finish([k, one[w], -two[w]], z + at, w, None)

        go([], ("", "", start))
        while todo:
            z, w, q = key = todo.pop()
            k = here[key]
            if q == START:
                finish([k, -two[w], -one[w]], z, w, q)
                asks([k, two[w]], z, self.second)
                for at, rest in zip(ends(self.second), self.rests):
                    finish([k, two[w], -one[w]], z + at, w, rest)
                    asks([k, two[w], one[w]], z + at, rest)
                    for more in ends(rest):
                        finish([k, two[w], one[w]], z + at + more, w, None)
                finish_first(k, z, w)
            elif q is None:
                finish([k], z, w, None)
            else:
                assert not isinstance(q, str)
                finish([k, -one[w]], z, w, q)
                asks([k, one[w]], z, q)
                for at in ends(q):
                    finish([k, one[w]], z + at, w, None)
        for z in {z for z, _ in table.end} | set(table.choice):
            kinds = table.ends_at(z) + ([table.choice[z]] if z in table.choice else [])
            if z:
                for x in kinds:
                    self.add(-x, *([table.choice[z[:-1]]] if z[:-1] in table.choice else []))
            for x, y in itertools.combinations(kinds, 2):
                self.add(-x, -y)
        return table


def even(env: Env) -> bool:
    """All runs of `x2` leave equally many ways to read `x1`. Lean has this case for pieces of any size (`gives_even`)."""
    return len({len(list(ends(r))) for r in env[2]}) == 1


def environments(m: int, t: int, q: int) -> dict[Env, tuple[object, object, object]]:
    out: dict[Env, tuple[object, object, object]] = {}
    for a, b, c in itertools.product(range(1, m + 1), range(1, t + 1), range(1, q + 1)):
        for x, y, z in itertools.product(trees(a, (False, True)), trees(b, (False, True)), trees(c, (None,))):
            out.setdefault(environment(x, y, z), (x, y, z))
    return out


def run(job: tuple[Env, int, bool]) -> tuple[Env, Optional[tuple[str, str]], float]:
    env, depth, twice = job
    began = time.process_time()
    return env, Search(*env, depth, twice).pair(), time.process_time() - began


def main() -> None:
    parser = argparse.ArgumentParser()
    for name in ("marks", "parts", "rests", "depth"):
        parser.add_argument(name, type=int)
    parser.add_argument("--without-yy", action="store_true")
    parser.add_argument("--processes", type=int, default=2)
    options = parser.parse_args()
    envs = environments(options.marks, options.parts, options.rests)
    jobs = [(e, options.depth, not options.without_yy) for e in envs if not even(e)]
    found, spent = 0, [0.0]
    with multiprocessing.Pool(options.processes) as pool:
        for env, pair, seconds in pool.imap_unordered(run, jobs):
            spent.append(seconds)
            if pair is not None:
                found += 1
                if found <= 5:
                    print(f"PAIR {pair[0]} {pair[1]}: {envs[env]}", flush=True)
    print(f"{len(envs)} environments, {len(envs) - len(jobs)} of them even; "
          f"of the {len(jobs)} others, up to {options.depth} tosses on a way: {found} with a pair, {len(jobs) - found} none; longest {max(spent):.1f} s, together {sum(spent):.0f} s")


if __name__ == "__main__":
    main()
