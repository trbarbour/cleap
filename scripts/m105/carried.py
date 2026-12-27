#!/usr/bin/env python3
"""Step M105: checks the runs of `m105` without Lean and compares the ways.

    carried.py DIR

The replies of `fresh` are worked out again with step M78's Python model of the cleaner. Where a way says that there is no solution, one is looked for in small numbers, for all rows and for
the rows that the evidence names."""
import importlib.util
import sys
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
SETS = ("known", "fresh", "unit", "sparse", "difference")
WAYS = ("fresh", "reuse", "all", "core", "after", "last")
LIMIT = 200
Row = tuple[tuple[int, ...], int]
Rows = tuple[Row, ...]


def load(step: str, file: str) -> Any:
    sys.path.insert(0, str(HERE.parent / step))
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


m94 = load("m94", "trial")


def read(text: str) -> Rows:
    return tuple((tuple(map(int, cs.split(","))), int(k)) for cs, k in (row.split(":") for row in text.split(";")))


def never(r: Row) -> bool:
    return r[1] > 0 and all(c >= 0 for c in r[0])


@cache
def reply(rows: Rows) -> str:
    """The unknown at place 1 goes, until one is left."""
    if any(map(never, rows)):
        return "gone"
    n = len(rows[0][0]) if rows else 1
    if n == 1:
        return "complete"
    kept: list[tuple[list[int], int]] = m94.clean([(list(cs), k) for cs, k in rows])
    left = m94.made(1, kept)
    if left is None:
        return "coefficient"
    return f"rows {len(left)}" if len(left) > LIMIT else reply(tuple((tuple(cs), k) for cs, k in left))


@cache
def solved(rows: Rows) -> bool:
    n = len(rows[0][0])
    most = {1: 40, 2: 12, 3: 7, 4: 5}.get(n, 3)
    return any(all(sum(c * x for c, x in zip(cs, xs, strict=True)) + k <= 0 for cs, k in rows) for xs in product(range(most), repeat=n))


def show(where: Path, name: str, kind: str) -> tuple[dict[str, float], dict[str, float]]:
    streams = [text.rstrip("\n").split("\t") for text in (where / f"{name}.{kind}").open()]
    lines = [text.rstrip("\n").split("\t") for text in (where / f"{name}.{kind}.out").open()]
    size = len(WAYS) + 2
    assert len(lines) == size * len(streams)
    ms: dict[str, float] = dict.fromkeys(WAYS, 0.0)
    calm: dict[str, float] = dict.fromkeys(WAYS, 0.0)
    slower: Counter[str] = Counter()
    worst: dict[str, float] = dict.fromkeys(WAYS, 0.0)
    count: Counter[str] = Counter()
    per: dict[str, Counter[str]] = {}
    names: Counter[tuple[int, int]] = Counter()
    for i, (key, _, start, *changes) in enumerate(streams):
        steps: dict[str, list[str]] = {}
        nanos: dict[str, float] = {}
        for line in lines[size * i:size * i + size]:
            assert line[0] == key
            steps[line[1]] = line[3].split("|")
            if line[2]:
                nanos[line[1]] = median(map(int, line[2].split(",")))
        moments = [("start", start), *((kind_, rows) for kind_, _, rows in (c.split("@") for c in changes))]
        for at, (what, text) in enumerate(moments):
            rows = read(text)
            now = {w: steps[w][at] for w in WAYS}
            plain = {w: "gone" if t.startswith("gone") else t for w, t in now.items()}
            assert plain["fresh"] == reply(rows), key
            count["moments"] += 1
            count["gone " + "fresh"] += plain["fresh"] == "gone"
            count["stops"] += plain["fresh"] not in ("gone", "complete")
            assert plain["reuse"] == plain["fresh"], key
            for w in ("all", "core", "after", "last"):
                if plain[w] == "gone":
                    count["gone " + w] += 1
                    count[f"more {w}"] += plain["fresh"] != "gone"
                    assert not solved(rows), key
                elif w != "last":
                    assert plain[w] == plain["fresh"], key
            assert plain["after"] == plain["core"], key
            count["fresh finds, last doesn't"] += plain["fresh"] == "gone" != plain["last"]
            if plain["core"] == "gone":
                used = read(steps["names"][at])
                assert not solved(used), key
                if steps["core"][at] != "gone 1" and at and steps["core"][at - 1][:4] != "gone":
                    count["fresh evidence with links"] += 1
                if not at or not steps["core"][at - 1].startswith("gone"):
                    names[len(used), len(rows)] += 1
            if at and steps["core"][at - 1].startswith("gone"):
                c = per.setdefault(what, Counter())
                c["after gone"] += 1
                c["carried"] += steps["names"][at] == steps["names"][at - 1] and plain["core"] == "gone"
                c["carried by all"] += steps["names all"][at] == steps["names all"][at - 1] and plain["all"] == "gone"
                c["new run finds it"] += plain["fresh"] == "gone"
                c["gone"] += plain["core"] == "gone"
                c["ordinary again"] += plain["core"] != "gone"
        quiet = all(not t.startswith("gone") for t in steps["core"])
        count["quiet"] += quiet
        for w in WAYS:
            ms[w] += nanos[w] / 1e6
            if quiet:
                calm[w] += nanos[w] / 1e6
            if nanos[w] > nanos["reuse"]:
                slower[w] += 1
                worst[w] = max(worst[w], (nanos[w] - nanos["reuse"]) / 1e6)
    print(f"\n== {name}, {kind}: {len(streams)} streams, {count['quiet']} of them with ordinary replies only; {dict(count)}")
    for what, c in per.items():
        print(f"  {what}: {dict(c)}")
    named = sum(u * k for (u, _), k in names.items())
    print(f"  new evidence {sum(names.values())}, rows named {named} of {sum(r * k for (_, r), k in names.items())}, one row only {sum(k for (u, _), k in names.items() if u == 1)}")
    print("  ms:", ", ".join(f"{w} {ms[w]:.2f}" for w in WAYS))
    print("  ms, ordinary replies only:", ", ".join(f"{w} {calm[w]:.2f}" for w in WAYS))
    print("  streams slower than reuse, and the largest loss in ms:", ", ".join(f"{w} {slower[w]} by {worst[w]:.3f}" for w in ("all", "core", "after")))
    return ms, calm


def main() -> None:
    where = Path(sys.argv[1])
    found = {(name, kind): show(where, name, kind)[0] for kind in ("grow", "edit") for name in SETS}
    print()
    for kind in ("grow", "edit"):
        for a, b in (("core", "reuse"), ("core", "all"), ("all", "reuse"), ("core", "after"), ("core", "fresh"), ("core", "last")):
            xs = [found[name, kind][a] / found[name, kind][b] for name in SETS]
            print(f"{kind}, {a} against {b}: {', '.join(f'{x:.2f}' for x in xs)}")


if __name__ == "__main__":
    main()
