#!/usr/bin/env python3
"""Step M61: the check of the runs of `m61`, and the counts.

    measure.py DIR

The requests are those of step M45 (`scripts/m45/measure.py cases DIR` writes them), and so is their order. What step M44 leaves is made again here
(`scripts/m44/measure.py`), and so are the rows of each class. Each derivation is worked out line by line by `scripts/m26/join.py`, each point is put into the
original guards, and for each tree with at most FULL vectors of remainders every vector is looked up: it must be in exactly one leaf.

The sets are step M45's. What is counted was fixed after a first look at the totals. After that look one rule was added to the search: where no condition names an
unknown to fix and the finder has no answer, the first open one is fixed."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Iterator
from itertools import product
from math import gcd
from pathlib import Path
from types import ModuleType
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent


def load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, HERE.parent / name / "measure.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


m44: Any = load("m44")
m45: Any = load("m45")
from join import derived  # type: ignore[import-not-found]  # noqa: E402

Row = tuple[list[int], int]
Class = tuple[int | None, ...]
FULL = 4096
SMALL = 6


def raised(k: int, g: int) -> int:
    return -(-k // g) * g


def class_row(d: int, at: Class, q: Any) -> Row:
    """What a need says of the points of a class, in the quotients of the fixed unknowns and the open ones, divided by the common divisor."""
    def inside(r: Row) -> Row:
        return [a if c is None else d * a for a, c in zip(r[0], at, strict=True)], r[1] + sum(a * (c or 0) for a, c in zip(r[0], at, strict=True))

    if isinstance(q, m44.Pair):
        (ls, l), (us, u) = inside(q.lower), inside(q.upper)
        cs, k = [a + b for a, b in zip(ls, us, strict=True)], raised(l, gcd(d, *ls)) + raised(u, gcd(d, *us))
    else:
        cs, k = inside(q)
    g = gcd(*cs)
    return ([c // g for c in cs], -(-k // g)) if g else (cs, k)


def leaves(d: int, at: Class, tokens: Iterator[str]) -> Iterator[tuple[Class, str]]:
    token = next(tokens)
    if token[0] == "L":
        yield at, token[1:]
        return
    assert token[0] == "B"
    i = int(token[1:])
    assert at[i] is None
    for c in range(d):
        yield from leaves(d, (*at[:i], c, *at[i + 1:]), tokens)


class Run(NamedTuple):
    system: str
    reply: str
    why: str
    classes: int
    steps: int
    leaves: int
    lines: int
    fixed: int
    old: str
    old_why: str
    old_cases: int
    old_steps: int
    direct: str
    every: int


def check(r: Any, fields: list[str]) -> Run:
    i = int(fields[1])
    reply, evidence, classes, steps, old, old_why, old_cases, old_steps, direct, _ = fields[3:]
    d, qs = m44.needs(r.guards, i)
    others = r.unknowns - 1
    assert int(fields[2]) == d and int(classes) <= 256
    count = lines = fixed = 0
    if reply == "point":
        y = tuple(map(int, evidence.split(",")))
        assert len(y) == r.unknowns and min(y) >= 0 and all(m44.total(g, y) <= 0 for g in r.guards), r.name
    elif reply == "excluded":
        tokens = iter(evidence.split(" "))
        found = list(leaves(d, (None,) * others, tokens))
        assert next(tokens, None) is None
        for at, text in found:
            assert derived((others, [class_row(d, at, q) for q in qs]), text), (r.name, at)
        if d ** others <= FULL:
            for y in product(range(d), repeat=others):
                assert sum(all(c is None or c == x for c, x in zip(at, y, strict=True)) for at, _ in found) == 1
        if r.unknowns <= 4:
            assert not any(all(m44.total(g, y) <= 0 for g in r.guards) for y in product(range(SMALL), repeat=r.unknowns)), r.name
        count, lines, fixed = len(found), sum(t.count(";") for _, t in found), max(sum(c is not None for c in at) for at, _ in found)
    assert "error" not in (evidence, old_why) and {"point", "excluded"} not in ({reply, old}, {reply, direct}, {old, direct}), r.name
    return Run(r.name, reply, evidence if reply == "stopped" else "", int(classes), int(steps), count, lines, fixed, old, old_why, int(old_cases), int(old_steps), direct, d ** others)


def main() -> None:
    out = Path(sys.argv[1])
    replies = 0
    for name, rs in m45.requests().items():
        lines = iter([line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()])
        runs: list[Run] = []
        for r in rs:
            for i in range(1, r.unknowns):
                if any(isinstance(q, m44.Pair) for q in m44.needs(r.guards, i)[1]):
                    line = next(lines)
                    assert line[:2] == [r.name, str(i)]
                    runs.append(check(r, line))
        assert next(lines, None) is None
        replies += len(runs)
        print(f"\n== {name}: {len(rs)} systems, {len(runs)} columns with a condition")
        for (a, b, c), k in sorted(Counter((f"{x.reply} {x.why}".strip(), f"{x.old} {x.old_why if x.old == 'stopped' else ''}".strip(), x.direct) for x in runs).items()):
            print(f"  {k:5} partial: {a}; all cases: {b}; the finder on the original rows: {c}")
        for reply in ("point", "excluded"):
            xs = [x for x in runs if x.reply == x.old == reply]
            if xs:
                print(f"  {reply} by both, {len(xs)}: classes {sum(x.classes for x in xs)} against {sum(x.old_cases for x in xs)}, most {max(x.classes for x in xs)} against "
                      f"{max(x.old_cases for x in xs)}; steps {sum(x.steps for x in xs)} against {sum(x.old_steps for x in xs)}; more classes than cases {sum(x.classes > x.old_cases for x in xs)}")
                if reply == "excluded":
                    print(f"    leaves {sum(x.leaves for x in xs)} against {sum(x.every for x in xs)}; lines {sum(x.lines for x in xs)} against {sum(int(x.old_why) for x in xs)}")
        es = [x for x in runs if x.reply == "excluded"]
        print(f"  excluded: one leaf {sum(x.leaves == 1 for x in es)} of {len(es)}, most leaves {max(x.leaves for x in es)}; remainders fixed at most {dict(sorted(Counter(x.fixed for x in es).items()))}; "
              f"largest product {max(x.every for x in es)}")
        ps = [x for x in runs if x.reply == "point"]
        print(f"  points: in the first class {sum(x.classes == 1 for x in ps)} of {len(ps)}, most classes {max(x.classes for x in ps)}")
        gain = {x.system for x in ps if x.direct == "stopped"}
        print(f"  systems without an answer from the finder {len({x.system for x in runs if x.direct == 'stopped'})}, with a point here {len(gain)}, "
              f"in the first class of some column {len({x.system for x in ps if x.direct == 'stopped' and x.classes == 1})}")
    print(f"\n{replies} replies agree")


if __name__ == "__main__":
    main()
