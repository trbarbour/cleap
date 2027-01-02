#!/usr/bin/env python3
"""Step M226: generated queries with a `match` on numbers, asked through `#logic_neg_find` and `#logic_neg_show`. PROTOCOL.md has the rules.

python3 scripts/m226/measure.py ask SEED COUNT DIR    # writes DIR/SEED.jsonl; first `lake build Cleap.Bridge.M226Graph Cleap.Bridge.AddRefRec`
python3 scripts/m226/measure.py before SEED COUNT DIR # the same with the public `#logic_graph`, whose body is the query as it was written
python3 scripts/m226/measure.py judge FILE ...        # compares the recorded replies with the truth
"""

from __future__ import annotations

import importlib.util
import random
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parents[1]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M225 = load("m225_measure", SCRIPTS / "m225" / "measure.py")
M219 = M225.M219


@dataclass(frozen=True)
class Num:
    value: int


@dataclass(frozen=True)
class Name:
    name: str


@dataclass(frozen=True)
class Failed:
    pass


@dataclass(frozen=True)
class Add:
    left: Term
    right: Term


@dataclass(frozen=True)
class Match:
    """`pred` is the name of the predecessor in the second branch."""

    on: Term
    zero: Term
    pred: str
    succ: Term


@dataclass(frozen=True)
class Guard:
    """`left + by ≤ right` between names, or `by ≤ right` where `left` is `None`."""

    left: str | None
    by: int
    right: str
    body: Term


@dataclass(frozen=True)
class Free:
    """An unknown number, with a guard that keeps it at or below `bound`."""

    name: str
    bound: str
    body: Term


@dataclass(frozen=True)
class Let:
    name: str
    value: Term
    body: Term


@dataclass(frozen=True)
class Choice:
    left: Term
    right: Term


Term = Num | Name | Failed | Add | Match | Guard | Free | Let | Choice


@dataclass(frozen=True)
class Val:
    """`count` successors of 0, or of a number without a value: the language is lazy, and a `match` looks at one successor only."""

    count: int
    total: bool = True


NONE = Val(0, False)


def text(t: Term) -> str:
    match t:
        case Num(k):
            return ".succ (" * (k - 1) + ".succ .zero" + ")" * (k - 1) if k else ".zero"
        case Name(x):
            return x
        case Failed():
            return "Logic.failed"
        case Add(a, b):
            return f"Cleap.Std.add ({text(a)}) ({text(b)})"
        case Match(on, zero, p, succ):
            return f"match {text(on)} with | .zero => ({text(zero)}) | .succ {p} => ({text(succ)})"
        case Guard(a, by, b, body):
            return f"atom!({by if a is None else f'{a} + {by}' if by else a} ≤ {b}) &> ({text(body)})"
        case Free(x, bound, body):
            return f"let {x} : N := free; atom!({x} ≤ {bound}) &> ({text(body)})"
        case Let(x, value, body):
            return f"let {x} : N := ({text(value)}); {text(body)}"
        case Choice(a, b):
            return f"({text(a)}) <|> ({text(b)})"


def values(t: Term, env: dict[str, Val]) -> set[Val]:
    """Every value, by a loop over those of each unknown. `NONE` stands for each term that has no other one. It doesn't know of cases, guards for a predecessor, or graphs."""
    match t:
        case Num(k):
            return {Val(k)}
        case Name(x):
            return {env[x]}
        case Failed():
            return {NONE}
        case Add(a, b):
            # By recursion on the first number.
            return {Val(u.count + v.count, v.total) if u.total else u for u in values(a, env) for v in values(b, env)}
        case Match(on, zero, p, succ):
            out = set[Val]()
            for u in values(on, env):
                out |= values(succ, {**env, p: Val(u.count - 1, u.total)}) if u.count else values(zero, env) if u.total else {NONE}
            return out
        case Guard(a, by, b, body):
            small, large = Val(0) if a is None else env[a], env[b]
            return values(body, env) if small.total and large.total and small.count + by <= large.count else {NONE}
        case Free(x, bound, body):
            # The guard stands behind the new name. So `z ≤ z` would bound nothing, and a loop couldn't be the truth.
            assert bound != x
            return set[Val]().union(*(values(body, {**env, x: Val(k)}) for k in range(env[bound].count + 1))) if env[bound].total else {NONE}
        case Let(x, value, body):
            return set[Val]().union(*(values(body, {**env, x: v}) for v in values(value, env)))
        case Choice(a, b):
            return values(a, env) | values(b, env)


def results(t: Term, env: dict[str, int]) -> set[int]:
    return {v.count for v in values(t, {x: Val(k) for x, k in env.items()}) if v.total}


def query(rng: random.Random, name: str) -> Any:
    """One or two unknown numbers, a name with a value, and matches on all of them, on the inputs and on sums. The names of predecessors are used again on purpose."""
    budget = rng.choice([1, 2, 2, 3])

    def number(nums: list[str], depth: int) -> Term:
        nonlocal budget
        kind = rng.choices(["name", "number", "add", "match"], [4, 2, 3 if depth else 0, 5 if depth and budget else 0])[0]
        if kind == "name":
            return Name(rng.choice(nums))
        if kind == "number":
            return Num(rng.randint(0, 3))
        if kind == "add":
            return Add(number(nums, depth - 1), number(nums, depth - 1))
        return split(nums, depth - 1)

    def split(nums: list[str], depth: int) -> Term:
        nonlocal budget
        budget -= 1
        # Mostly a name that was there before, so that one number is matched on more than once.
        on: Term = Name(rng.choice(nums[-3:])) if rng.random() < 0.8 else Add(Name(rng.choice(nums)), Name(rng.choice(nums)))
        p = rng.choice(["p", "p", "r"])
        return Match(on, branch(nums, depth), p, branch([x for x in nums if x != p] + [p, p], depth))

    def guarded(nums: list[str], body: Term, most: int) -> Term:
        for _ in range(rng.randint(0, most)):
            body = Guard(rng.choice([None, *nums]), rng.randint(0, 3), rng.choice(nums), body)
        return body

    def branch(nums: list[str], depth: int) -> Term:
        kind = rng.choices(["number", "failed", "own"], [6, 1, 2])[0]
        if kind == "failed":
            return Failed()
        if kind == "own":
            bound = rng.choice(nums)
            return Free("z", "x" if bound == "z" else bound, number([x for x in nums if x != "z"] + ["z", "z"], depth))
        return guarded(nums, number(nums, depth), 1)

    nums = [*M219.INPUTS, "x"]
    if rng.random() < 0.4:
        nums.append("w")
    y: Term = split(nums, 0) if rng.random() < 0.4 else number(nums, 1)
    again = budget
    budget = max(budget, 1)
    seen = [*nums, "y"]
    shape = rng.choice(["sum", "match", "match", "choice"])
    end = Choice(branch(seen, 1), split(seen, 1)) if shape == "choice" else split(seen, 1) if shape == "match" else Add(split(seen, 0), number(seen, 1 if again else 0))
    body: Term = Let("y", y, guarded(seen, end, 1))
    for x in reversed(nums[2:]):
        body = Free(x, rng.choice(M219.INPUTS), body)
    return M219.Query(name, body)


def queries(seed: int, count: int) -> list[Any]:
    rng = random.Random(f"m226 {seed}")
    return [query(rng, f"q{seed}_{i}") for i in range(count)]


# The requests, the judge and the files are those of steps M219 and M225.
M219.text, M219.results, M219.queries = text, results, queries
M225.GRAPH = "#m226_graph"
M225.HEAD = M225.HEAD.replace("M225Graph", "M226Graph")

if __name__ == "__main__":
    match sys.argv[1:]:
        case ["ask", seed, count, out]:
            M225.ask(int(seed), int(count), Path(out).resolve())
        case ["before", seed, count, out]:
            M225.GRAPH = "#logic_graph"
            M225.ask(int(seed), int(count), Path(out).resolve())
        case ["judge", *files] if files:
            M225.judge([Path(f) for f in files])
        case _:
            sys.exit(__doc__)
