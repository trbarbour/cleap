#!/usr/bin/env python3
"""Step REP132: is there a pair of pieces that agrees on nine tests and differs in the tenth one, `y`?

    python3 scripts/rep132/search.py 4          the 64 environments that step REP122 leaves open, up to 4 tosses on a way
    python3 scripts/rep132/search.py 3 --without-yy     a control: without the ninth test the solver has to find pairs

A solver (python-sat) looks for the forms of two pieces. Both fields always show `false`, and all choices are at one
place, so that a client sees only the form of each tree. A piece may toss, and it may read either field before any toss
or end. The search asks for less than the nine tests do: it leaves out what the pieces give. So an answer `none` holds
for all pieces with so many tosses on a way, whatever they give. It is no proof for longer pieces, and Lean doesn't
check it.
"""

import argparse
import importlib.util
import itertools
import multiprocessing
import sys
import time
from pathlib import Path
from types import ModuleType
from typing import Iterator, Optional, Union

from pysat.solvers import Cadical153  # type: ignore[import-untyped]

# The form of a tree of choices: `None` is an end.
Form = Optional[tuple["Form", "Form"]]
# What a run knows: nothing, or `x2` and the form that is left of `x1`. `None` as a form says that both are known.
Start = str
State = Union[Start, Form]
START: Start = "start"
Side = int
Env = tuple[str, Form, tuple[Form, ...]]
Position = str


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def ends(form: Form, at: Position = "") -> Iterator[Position]:
    if form is None:
        yield at
    else:
        for side in (0, 1):
            yield from ends(form[side], at + str(side))


def nodes(form: Form, at: Position = "") -> Iterator[Position]:
    if form is not None:
        yield at
        for side in (0, 1):
            yield from nodes(form[side], at + str(side))


def below(form: Form, at: Position) -> Form:
    for side in at:
        assert form is not None
        form = form[int(side)]
    return form


def fill(form: Form, rests: Iterator[Form]) -> Form:
    if form is None:
        return next(rests)
    left = fill(form[0], rests)
    return left, fill(form[1], rests)


class Table:
    """The tree of a piece from a state: at which positions it has a choice, and where it ends in which state."""

    def __init__(self) -> None:
        self.choice: dict[Position, int] = {}
        self.end: dict[tuple[Position, State], int] = {}

    def ends_at(self, at: Position) -> list[int]:
        return [y for (z, _), y in self.end.items() if z == at]


class Search:
    """The clauses for one environment. `x2` has the form `second`, and `rests` are left of `x1` after its runs."""

    def __init__(self, second: Form, rests: tuple[Form, ...], depth: int, twice: bool) -> None:
        self.count, self.solver = 0, Cadical153()
        self.second, self.rests, self.depth = second, rests, depth
        self.first = fill(second, iter(rests))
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
                # `x1` settles `x2` here, and reading it first has the same form as reading it after `x2`.
                self.add(-one[w], two[w])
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
        for (z, _), y in self.table[0, START].end.items():
            if z in self.table[1, START].choice:
                a = self.new()
                self.add(-a, y)
                self.add(-a, self.table[1, START].choice[z])
                apart.append(a)
        self.add(*apart)

    def new(self) -> int:
        self.count += 1
        return self.count

    def add(self, *clause: int) -> None:
        self.solver.add_clause(list(clause))

    def shows(self, state: State) -> Form:
        if state == START:
            return self.first
        assert not isinstance(state, str)
        return state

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

        go([], ("", "", start))
        while todo:
            z, w, q = key = todo.pop()
            k = here[key]
            if q == START:
                finish([k, -two[w]], z, w, q)
                asks([k, two[w]], z, self.second)
                for at, rest in zip(ends(self.second), self.rests):
                    finish([k, two[w], -one[w]], z + at, w, rest)
                    asks([k, one[w]], z + at, rest)
                    for more in ends(rest):
                        finish([k, one[w]], z + at + more, w, None)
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

    def agree(self, p: Side, start: State, twice: bool) -> None:
        """The tests with the fields after a run, and `yy`. Where `p` ends, the other piece has ends that show the same.
        """
        mine, other = self.table[p, start], self.table[1 - p, start]
        for (z, q), x in mine.end.items():
            form = self.shows(q)
            for at in [*nodes(form), *ends(form)]:
                for r in self.states:
                    y = other.end.get((z + at, r))
                    if y is None:
                        continue
                    if below(form, at) != self.shows(r):
                        self.add(-x, -y)
                    elif start == START and twice:
                        self.add(-x, -y, self.same(p, q, at, r))
            for at in ends(form):
                if z + at in other.choice:
                    self.add(-x, -other.choice[z + at])

    def same(self, p: Side, q: State, at: Position, r: State) -> int:
        """The piece `p` from the state `q` has below `at` the form of the other one from the state `r`."""
        key = (p, q, at, r)
        if key in self.same_:
            return self.same_[key]
        x = self.same_[key] = self.new()
        a, b = self.table[p, q], self.table[1 - p, r]
        there = {z[len(at):] for z in {*a.choice, *(z for z, _ in a.end)} if z.startswith(at)}
        for z in there | set(b.choice) | {z for z, _ in b.end}:
            sides = [(a.choice.get(at + z), a.ends_at(at + z)), (b.choice.get(z), b.ends_at(z))]
            for (node, _), (node_, ends_) in (sides, sides[::-1]):
                if node is not None:
                    for y in ends_:
                        self.add(-x, -node, -y)
                    if node_ is None and not ends_:
                        self.add(-x, -node)
            for (_, leaves), (node_, ends_) in (sides, sides[::-1]):
                if node_ is None and not ends_:
                    for y in leaves:
                        self.add(-x, -y)
        for n in range(len(at)):
            self.add(-x, *([a.choice[at[:n]]] if at[:n] in a.choice else []))
        return x

    def pair(self) -> Optional[tuple[str, str]]:
        """Two pieces, if there are any: `1` and `2` for a field that is read, `.` for an end."""
        if not self.solver.solve():
            return None
        true = {x for x in self.solver.get_model() if x > 0}

        def piece(p: Side, w: Position) -> str:
            asked = "".join(name for name, read in zip("21", reversed(self.read[p]))
                            if read[w] in true and not (w and read[w[:-1]] in true))
            return asked + (f"({piece(p, w + '0')},{piece(p, w + '1')})" if self.toss[w] in true else ".")

        return piece(0, ""), piece(1, "")


def form_of(tree: object) -> Form:
    if isinstance(tree, bool):
        return None
    assert isinstance(tree, tuple)
    return form_of(tree[-2]), form_of(tree[-1])


def open_environments() -> Iterator[Env]:
    cover = load("rep122", "cover")
    for label, x1, x2 in cover.five():
        runs = cover.runs_of(x1, x2)
        if (len({value for _, value, _ in runs}) == 1 and not cover.by_113(x1, x2) and not cover.full(x1, x2)
                and cover.scale(x1, x2, 12) is None):
            yield label, form_of(x2), tuple(form_of(rest) for _, _, rest in runs)


def run(job: tuple[Env, int, bool]) -> tuple[str, Optional[tuple[str, str]], float]:
    (label, second, rests), depth, twice = job
    began = time.process_time()
    return label, Search(second, rests, depth, twice).pair(), time.process_time() - began


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("depth", type=int)
    parser.add_argument("--without-yy", action="store_true")
    parser.add_argument("--only", default="", help="a part of the label of the environments")
    options = parser.parse_args()
    jobs = [(env, options.depth, not options.without_yy) for env in open_environments() if options.only in env[0]]
    found, spent = 0, []
    with multiprocessing.Pool() as pool:
        for label, pair, seconds in pool.imap_unordered(run, jobs):
            spent.append(seconds)
            if pair is not None:
                found += 1
                print(f"PAIR {pair[0]} {pair[1]}: {label}", flush=True)
    print(f"{len(jobs)} environments, up to {options.depth} tosses on a way: {found} with a pair, {len(jobs) - found} "
          f"none; longest {max(spent):.1f} s, together {sum(spent):.0f} s")


if __name__ == "__main__":
    main()
