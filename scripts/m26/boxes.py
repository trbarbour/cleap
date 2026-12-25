#!/usr/bin/env python3
"""Step M26: step M25's finite box on the requests that the steps M17, M23 and M24 leave open.

    boxes.py           prints the tables of `Cleap/Bridge/M26Boxes.lean`
    boxes.py --check   compares them with the file

`boxes.tsv` is written by `join.py SCRIPTS --write`, and has for each of these requests
  box        for each unknown the multipliers of its bound, and the sides that follow, or `-` where a bound is below zero;
  unbounded  an unknown i, a denominator d, a solution z/d of the guards in fractions, and a direction in which i grows for ever, so that no
             box exists; then a derivation in the form of step M23, which excludes the request.
The derivations were found by hand from the bounds of the other unknowns. The other certificates are proposed by `scripts/m25/propose.py`. They are checked here by other code, and by Lean's kernel in the build."""
import ast
import re
import sys
import textwrap
from typing import Any, NamedTuple

from check import System, systems
from manifest import HERE, Row, module

BOXES = HERE / "boxes.tsv"
DERIVATIONS = {
    "E:638": "2r0+1r3+2u1=0,0,0,0,3:-2;/3l0=0,0,0,0,1:0;1r1+2r4+4l1=0,3,0,3,0:1;!l2",
    "E:669": "1r2+1u0=0,-2,2:-3;/2l0=0,-1,1:-1;1r3+1u0=0,2,-2:3;/2l2=0,1,-1:2;1l1+1l3=0,0,0:1;!l4",
    "E:5702": "2r4+1r5+3u1=0,0,2,0:-3;/2l0=0,0,1,0:-1;1r5+2l1=0,1,0,2:1;!l2",
    "E:8807": "1r2+1u1+1u3=-2,0,2,0:3;/2l0=-1,0,1,0:2;1r3+1u3=2,0,-2,0:-3;/2l2=1,0,-1,0:-1;1l1+1l3=0,0,0,0:1;!l4"}


class Box(NamedTuple):
    multipliers: list[list[int]]
    sides: list[int] | None


class Unbounded(NamedTuple):
    unknown: int
    denominator: int
    fraction: list[int]
    direction: list[int]
    derivation: str


def deduced(system: System, multipliers: list[list[int]]) -> list[int] | None:
    """The sides that the sums of guards give, or None if one of them is below zero. A sum that doesn't bound its unknown is an error."""
    n, guards = system
    assert len(multipliers) == n
    out = []
    for i, ms in enumerate(multipliers):
        assert min(ms) >= 0
        cs = [sum(m * row[j] for m, (row, _) in zip(ms, guards, strict=True)) for j in range(n)]
        k = sum(m * c for m, (_, c) in zip(ms, guards, strict=True))
        assert min(cs) >= 0 and (k > 0 or cs[i] > 0), f"no bound on the unknown {i}"
        if k > 0:
            return None
        out.append(-k // cs[i])
    return out


def empty(sides: list[int], guards: list[Row]) -> bool:
    """No list of numbers up to the sides satisfies the guards. A part of the box is left out only where a guard fails in all of it."""
    if any(sum(min(0, c) * u for c, u in zip(cs, sides, strict=True)) + k > 0 for cs, k in guards):
        return True
    return bool(sides) and all(empty(sides[1:], [(cs[1:], k + cs[0] * t) for cs, k in guards]) for t in range(sides[0] + 1))


def excludes(system: System, found: Box | Unbounded) -> bool:
    """Whether the box is an exclusion. The other kind is checked too, but for its derivation, and is none."""
    n, guards = system
    if isinstance(found, Box):
        assert deduced(system, found.multipliers) == found.sides
        return found.sides is None or empty(found.sides, guards)
    i, d, z, r, _ = found
    assert d > 0 and r[i] > 0 and len(z) == len(r) == n and min(z + r) >= 0
    assert all(sum(c * x for c, x in zip(cs, z, strict=True)) + d * k <= 0 for cs, k in guards)
    assert all(sum(c * x for c, x in zip(cs, r, strict=True)) <= 0 for cs, _ in guards)
    return False


def proposed(name: str, system: System) -> Box | Unbounded:
    m25 = module(HERE / "../m25/propose.py")
    n, guards = system
    sums = [m25.multipliers(n, guards, i) for i in range(n)]
    if None not in sums:
        return Box(sums, deduced(system, sums))
    i = sums.index(None)
    z, d = m25.whole(m25.fraction(n, guards))
    return Unbounded(i, d, z, m25.whole(m25.direction(n, guards, i))[0], DERIVATIONS[name])


def line(name: str, found: Box | Unbounded) -> str:
    return "\t".join([name, "any", "box" if isinstance(found, Box) else "unbounded", *("-" if x is None else str(x) for x in found)]) + "\n"


def frozen_boxes() -> dict[str, Box | Unbounded]:
    out: dict[str, Box | Unbounded] = {}
    for text in BOXES.open():
        name, value, kind, *rest = text.rstrip("\n").split("\t")
        fields: list[Any] = [None if x == "-" else x if "!" in x else ast.literal_eval(x) for x in rest]
        assert value == "any" and kind in ("box", "unbounded") and name not in out, text
        out[name] = Box(*fields) if kind == "box" else Unbounded(*fields)
    return out


def lean(derivation: str) -> str:
    """The text of a derivation as Lean's `Derivation`."""
    def source(name: str) -> str:
        return f".{ {'r': 'row', 'l': 'line', 'u': 'unknown'}[name[0]]} {name[1:]}"

    def rule(how: str) -> str:
        parts = [(p[1], p[2]) for p in re.finditer(r"(\d+)([rlu]\d+)", how)]
        return f".div {parts[0][0]} ({source(parts[0][1])})" if how[0] == "/" else f".sum [{', '.join(f'({m}, {source(s)})' for m, s in parts)}]"

    *steps, end = derivation.split(";")
    lines = []
    for step in steps:
        how, says = step.split("=")
        cs, k = says.split(":")
        lines.append(f"⟨{rule(how)}, ([{cs.replace(',', ', ')}], {k})⟩")
    return f"⟨[{', '.join(lines)}], {source(end[1:])}⟩"


def tables() -> list[str]:
    drawn = systems()
    boxes, blocked = [], []
    for name, found in frozen_boxes().items():
        i = int(name.removeprefix("E:"))
        n, guards = drawn[i]
        if isinstance(found, Box):
            boxes.append(f"⟨{i}, {n}, {guards}, {found.multipliers}, {'none' if found.sides is None else f'some {found.sides}'}⟩")
        else:
            blocked.append(f"⟨{i}, {n}, {guards}, {found.unknown}, {found.denominator}, {found.fraction}, {found.direction}, {lean(found.derivation)}⟩")
    return [f"def {name} : List {kind} := [\n" + ",\n".join(
        textwrap.fill(x, 136, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False) for x in entries) + "]\n"
        for name, kind, entries in (("boxes", "Boxed", boxes), ("unbounded", "Unboxed", blocked))]


def main() -> None:
    if "--check" in sys.argv:
        text = (HERE / "../../Cleap/Bridge/M26Boxes.lean").read_text()
        assert all(t in text for t in tables()), "the tables of M26Boxes.lean aren't those of boxes.tsv"
        print("the tables of M26Boxes.lean are those of boxes.tsv")
    else:
        print("\n".join(tables()), end="")


if __name__ == "__main__":
    main()
