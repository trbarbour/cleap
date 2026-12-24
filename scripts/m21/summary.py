#!/usr/bin/env python3
"""Step M21: the counts of a run, and its outcomes against the frozen `points.tsv`.

    summary.py DIR [--write]

A line of DIR/seek and DIR/control: the system, the value, the outcome of step M15, the library's member, the reply of the bounded search, its side,
the numbers (innermost binder first), the units of work, the check at the request, microseconds, how many unknowns, and the guards."""
import ast
import sys
from collections import Counter
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
Row = tuple[list[int], int]


class Line(NamedTuple):
    system: str
    value: int
    before: str
    library: str
    reply: str
    side: str
    numbers: list[int] | None
    work: int
    check: str
    micros: int
    unknowns: int
    guards: list[Row]


def place(x: Line) -> tuple[str, int, int]:
    """The order of `residual.tsv`."""
    name, index = x.system.split(":")
    return name, int(index), x.value


def read(path: Path) -> list[Line]:
    lines = []
    for text in path.open():
        f = text.rstrip("\n").split("\t")
        lines.append(Line(f[0], int(f[1]), f[2], f[3], f[4], f[5], None if f[6] == "-" else ast.literal_eval(f[6]), int(f[7]), f[8],
                          int(f[9]), int(f[10]), ast.literal_eval(f[11])))
    return sorted(lines, key=place)


def stored() -> dict[tuple[str, int], list[int]]:
    """The numbers that step M15 recorded for its results, innermost binder first."""
    out = {}
    for text in (HERE / "../m15/residual.tsv").open():
        name, value, outcome, evidence = text.rstrip("\n").split("\t")
        if outcome == "result":
            out[name, int(value)] = ast.literal_eval(evidence)
    return out


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {median(xs):.0f}, largest {xs[-1]}"


def both(xs: list[Line]) -> str:
    systems = Counter(x.system for x in xs)
    return f"{len(xs)} requests in {len(systems)} systems, both 0 and 3 in {sum(k == 2 for k in systems.values())}"


def main() -> None:
    where = Path(sys.argv[1])
    seek, control = read(where / "seek"), read(where / "control")
    assert len({(x.system, x.value) for x in seek + control}) == len(seek + control) == 900
    before = stored()
    found = [x for x in seek if x.numbers is not None]
    for x in found:
        assert x.numbers is not None and x.check == f"member {x.numbers[::-1]}", x
    print(f"asked: {both(seek)}; the library's finder has a member for {sum(x.library != 'none' for x in seek)}")
    for key, k in sorted(Counter((x.before, x.reply) for x in seek).items()):
        print(f"{k:6}  M15: {key[0]}, now: {key[1]}")
    print("found:", both(found))
    print("new:", both([x for x in found if (x.system, x.value) not in before]))
    print(f"recorded results found again: {sum((x.system, x.value) in before for x in found)} of {len(before)}, with the same numbers "
          f"{sum(before.get((x.system, x.value)) == x.numbers for x in found)}")
    print("side of the box:", ", ".join(f"{s}: {k}" for s, k in sorted(Counter(int(x.side) for x in found).items())))
    for title, xs in [("found", found), ("missed", [x for x in seek if x.numbers is None]), ("control", control)]:
        print(f"{title}, units of work: {spread([x.work for x in xs])}; microseconds: {spread([x.micros for x in xs])}")
    print("control, requests that step M15 excludes:", dict(Counter((x.reply, x.side) for x in control)))
    frozen = "".join("\t".join([x.system, str(x.value), x.before, x.reply, x.side, str(x.numbers or "-"), str(x.work)]) + "\n" for x in seek)
    target = HERE / "points.tsv"
    if "--write" in sys.argv:
        target.write_text(frozen)
        print("written: points.tsv")
    else:
        assert target.read_text() == frozen, "the outcomes differ from points.tsv"
        print("the same as points.tsv")


if __name__ == "__main__":
    main()
