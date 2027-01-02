#!/usr/bin/env python3
"""Step M234: generated queries with a `match` on a sum whose parts may have no value. PROTOCOL.md has the rules.

python3 scripts/m234/measure.py ask SEED COUNT DIR    # writes DIR/SEED.jsonl; first `lake build Cleap.Bridge.M234Graph Cleap.Bridge.AddRefRec`
python3 scripts/m234/measure.py before SEED COUNT DIR # the same with step M226's `#m226_graph`
python3 scripts/m234/measure.py old SEED COUNT DIR    # step M226's queries of that seed with `#m234_graph`
python3 scripts/m234/measure.py judge FILE ...        # compares the recorded replies with the truth
python3 scripts/m234/measure.py judge-old FILE ...    # the same for step M226's queries
python3 scripts/m234/measure.py same FILE FILE        # the replies that differ between two records
"""

from __future__ import annotations

import importlib.util
import random
import sys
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


M226 = load("m226_measure", SCRIPTS / "m226" / "measure.py")
M225, M219 = M226.M225, M226.M219
Num, Name, Failed, Add, Match, Guard, Free, Let, Choice = M226.Num, M226.Name, M226.Failed, M226.Add, M226.Match, M226.Guard, M226.Free, M226.Let, M226.Choice
OLD = M226.queries


def query(rng: random.Random, name: str) -> Any:
    """`x` is an unknown below an input, and `y` a name that may have no value. Then one or two matches on sums with `y`, whose branches use the predecessor or not."""
    nums = [*M219.INPUTS, "x"]

    def value(seen: list[str]) -> Any:
        return rng.choice([Name(rng.choice(seen)), Name(rng.choice(seen)), Num(rng.randint(0, 2)), Add(Name(rng.choice(seen)), Num(1))])

    def guard(seen: list[str], body: Any) -> Any:
        return Guard(rng.choice([None, *seen]), rng.randint(0, 3), rng.choice(seen), body)

    def partial() -> Any:
        """A value with a guard, one of two values, a branch without a value, or none at all."""
        kind = rng.choices(["guard", "choice", "match", "none"], [6, 1, 2, 1])[0]
        if kind == "guard":
            return guard(nums, value(nums))
        if kind == "choice":
            return Choice(guard(nums, value(nums)), value(nums))
        if kind == "match":
            arms = [Failed(), value(nums)]
            rng.shuffle(arms)
            return Match(Name(rng.choice(nums)), arms[0], "q", arms[1])
        return Failed()

    def total() -> Any:
        """A sum with `y`. Addition looks at its first part first."""
        kind = rng.choices(["second", "first", "nested", "number", "twice"], [10, 2, 3, 2, 1])[0]
        a, b = Name(rng.choice(nums)), Name(rng.choice(nums))
        match kind:
            case "second":
                return Add(a, Name("y"))
            case "first":
                return Add(Name("y"), a)
            case "nested":
                return rng.choice([Add(Add(a, b), Name("y")), Add(a, Add(b, Name("y"))), Add(Add(a, Name("y")), b)])
            case "number":
                return Add(Num(rng.randint(1, 2)), Name("y"))
        return Add(Name("y"), Name("y"))

    def split(on: Any, seen: list[str], more: int) -> Any:
        p = rng.choice(["p", "r"])
        inner = [s for s in seen if s != p]
        kind = rng.choices(["ignore", "demand", "both", "again", "failed"], [4, 4, 1, 4 if more else 0, 1])[0]
        succ = {
            "ignore": lambda: value(inner),
            "demand": lambda: Add(Name(p), value(inner)) if rng.random() < 0.5 else Name(p),
            "both": lambda: Choice(Name(p), value(inner)),
            "again": lambda: split(rng.choice([on, Name(p), Name(p), Name(rng.choice(inner))]), [*inner, p], more - 1),
            "failed": Failed,
        }[kind]()
        zero = Failed() if rng.random() < 0.15 else value(seen)
        return Match(on, zero, p, guard(inner, succ) if rng.random() < 0.25 else succ)

    on = total()
    named = rng.random() < 0.5
    at = Name("t") if named else on
    body = split(at, nums, rng.randint(0, 1))
    shape = rng.choice(["match", "match", "sum", "choice"])
    if shape == "sum":
        body = Add(body, rng.choice([value(nums), split(at, nums, 0)]))
    if shape == "choice":
        body = Choice(body, guard(nums, value(nums)))
    if named:
        body = Let("t", on, body)
    return M219.Query(name, Free("x", rng.choice(M219.INPUTS), Let("y", partial(), body)))


def queries(seed: int, count: int) -> list[Any]:
    rng = random.Random(f"m234 {seed}")
    return [query(rng, f"s{seed}_{i}") for i in range(count)]


def use(graph: str, drawn: Any) -> None:
    """Steps M219's and M225's requests, files and judge, with this command and these queries."""
    M219.queries = drawn
    M225.GRAPH = graph
    M225.HEAD = M225.HEAD.replace("M226Graph", "M234Graph")


def same(one: Path, two: Path) -> None:
    a, b = ({(r["key"], r["what"]): r["text"] for r in M219.records(p) if "key" in r} for p in (one, two))
    assert a.keys() == b.keys()
    differ = [k for k in a if a[k] != b[k]]
    print(f"{len(a)} messages, {len(differ)} differ")
    for key, what in differ:
        print(f"  {key}, {what}: {a[key, what].splitlines()[0][:100]} | {b[key, what].splitlines()[0][:100]}")


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["ask" | "before" | "old" as how, seed, count, out]:
            use("#m226_graph" if how == "before" else "#m234_graph", OLD if how == "old" else queries)
            M225.ask(int(seed), int(count), Path(out).resolve())
        case ["judge" | "judge-old" as how, *files] if files:
            use("", OLD if how == "judge-old" else queries)
            M225.judge([Path(f) for f in files])
        case ["same", one, two]:
            same(Path(one), Path(two))
        case _:
            sys.exit(__doc__)
