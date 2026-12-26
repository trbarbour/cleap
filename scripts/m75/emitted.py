#!/usr/bin/env python3
"""Step M75: how often a function that Lean emitted runs step M30's finder, on every path through its C code.

    emitted.py ROOT

ROOT is the checkout, after `lake build`. The program reads the C code of the steps M41, M51 and M75, and goes through both branches of each `if`, all cases of
each `switch` and every `goto`. It prints the set of the possible numbers of runs. A loop on the way, or a statement that it doesn't know, is an error."""
import re
import sys
from pathlib import Path
from typing import NamedTuple, Union

TARGET = "lp_KicsLean_Cleap_Bridge_M30Bound_find"
FUNCTIONS = {"M51Retire": ["M51Retire_first", "M51Retire_after", "M51Retire_find", "M51Retire_seek", "M51Retire_seekValue"],
             "M75Once": ["M75Once_rest", "M75Once_join", "M75Once_find", "M75Once_seek", "M75Once_seekValue"], "M41Pair": ["M41Pair_find"]}


class Simple(NamedTuple):
    text: str


class Label(NamedTuple):
    name: str
    body: "Block"


class Choice(NamedTuple):
    """The branches of an `if` or a `switch`. An `if` without `else` has an empty one."""
    test: str
    branches: "list[Block]"


Statement = Union[Simple, Label, Choice]
Block = list[Statement]


class Reader:
    def __init__(self, text: str) -> None:
        self.text, self.at = text, 0

    def match(self, pattern: str) -> "re.Match[str] | None":
        m = re.compile(r"\s*" + pattern).match(self.text, self.at)
        if m:
            self.at = m.end()
        return m

    def need(self, pattern: str) -> "re.Match[str]":
        m = self.match(pattern)
        assert m, f"expected {pattern} at: {self.text[self.at:self.at + 80]!r}"
        return m

    def test(self) -> str:
        """A condition in parentheses."""
        self.need(r"\(")
        start, depth = self.at, 1
        while depth:
            depth += {"(": 1, ")": -1}.get(self.text[self.at], 0)
            self.at += 1
        return self.text[start:self.at - 1]

    def block(self) -> Block:
        self.need(r"\{")
        out: Block = []
        while not self.match(r"\}"):
            out.append(self.statement())
        return out

    def statement(self) -> Statement:
        if self.match(r"if\b"):
            test = self.test()
            yes = self.block()
            return Choice(test, [yes, self.block() if self.match(r"else\b") else []])
        if self.match(r"switch\b"):
            test = self.test()
            self.need(r"\{")
            branches: list[Block] = []
            closed = False
            while not self.match(r"\}"):
                closed = self.need(r"(case \d+|default):")[1] == "default" or closed
                branches.append(self.block())
            assert closed, "a switch without a default"
            return Choice(test, branches)
        if m := self.match(r"(\w+):(?!:)"):
            return Label(m[1], self.block())
        return Simple(self.need(r"([^;{}]*);")[1])


def bodies(code: str) -> dict[str, str]:
    """The text of each function that the file defines, from its first brace."""
    out: dict[str, str] = {}
    starts = list(re.finditer(r"^(?:LEAN_EXPORT |static )?[\w* ]+?\b(\w+)\([^;{}]*\)\{$", code, re.M))
    for m, after in zip(starts, [*(m.start() for m in starts[1:]), len(code)]):
        out[m[1]] = code[m.end() - 1:after]
    return out


class Counter:
    def __init__(self, code: str) -> None:
        self.bodies = bodies(code)
        self.known: dict[str, frozenset[int]] = {TARGET: frozenset({1})}
        self.open: list[str] = []

    def reaches(self, name: str, seen: "set[str] | None" = None) -> bool:
        seen = set() if seen is None else seen
        if name == TARGET:
            return True
        if name in seen or name not in self.bodies:
            return False
        seen.add(name)
        return any(self.reaches(c, seen) for c in set(re.findall(r"\b(\w+)\(", self.bodies[name])))

    def runs(self, name: str) -> frozenset[int]:
        if not self.reaches(name):
            return frozenset({0})
        if name not in self.known:
            assert name not in self.open, f"{name} calls itself on the way to the target"
            self.open.append(name)
            self.known[name] = frozenset(self.walk(Reader(self.bodies[name]).block(), [], ()))
            self.open.pop()
        return self.known[name]

    def calls(self, text: str) -> frozenset[int]:
        total = frozenset({0})
        for name in re.findall(r"\b(\w+)\(", text):
            total = frozenset(a + b for a in total for b in self.runs(name))
        return total

    def walk(self, block: Block, scopes: "list[tuple[Block, int]]", jumps: tuple[str, ...], start: int = 0) -> set[int]:
        """The runs from here to a `return`. `scopes` has the blocks around, with the place to go on after this one."""
        for i in range(start, len(block)):
            s = block[i]
            here = [*scopes, (block, i + 1)]
            if isinstance(s, Label):
                return self.walk(s.body, here, jumps)
            if isinstance(s, Choice):
                test = self.calls(s.test)
                return {a + b for a in test for branch in s.branches for b in self.walk(branch, here, jumps)}
            now = self.calls(s.text)
            if s.text.startswith("return"):
                return set(now)
            if m := re.fullmatch(r"goto (\w+)", s.text):
                assert m[1] not in jumps, f"a loop by {m[1]}"
                for depth in range(len(here) - 1, -1, -1):
                    for t in here[depth][0]:
                        if isinstance(t, Label) and t.name == m[1]:
                            return self.walk(t.body, [*here[:depth], (here[depth][0], here[depth][0].index(t) + 1)], (*jumps, m[1]))
                raise AssertionError(f"no label {m[1]}")
            if now != {0}:
                rest = self.walk(block, scopes, jumps, i + 1)
                return {a + b for a in now for b in rest}
        assert scopes, "the end without a return"
        around, after = scopes[-1]
        return self.walk(around, scopes[:-1], jumps, after)


def main() -> None:
    build = Path(sys.argv[1]) / ".lake/build/ir/Cleap/Bridge"
    # Step M75's code calls step M51's, so both are read as one program.
    code = "\n".join((build / f"{module}.c").read_text() for module in FUNCTIONS)
    counter = Counter(code)
    for module, names in FUNCTIONS.items():
        for name in names:
            full = f"lp_KicsLean_Cleap_Bridge_{name}"
            shown = full if full in counter.bodies else f"{full}___redArg"
            print(f"{name}: " + (" or ".join(map(str, sorted(counter.runs(shown)))) if shown in counter.bodies else "not emitted"))


if __name__ == "__main__":
    main()
