#!/usr/bin/env python3
"""Step M199: `(changing := x)` with the guards tightened before the first search. PROTOCOL.md has the rules.

    git worktree add NOW 001d87805 && git -C NOW apply scripts/m199/tighten.patch     # the disposable copy
    python3 scripts/m199/measure.py draw DIR                    # writes desks.in and wanted.in, once, on the base
    python3 scripts/m199/measure.py ask SIDE WORKTREE DIR       # SIDE is before or now: step M189A's `any` and `value`, and the new desks
    python3 scripts/m199/measure.py recorded SIDE WORKTREE DIR  # the requests of steps M180A and M188A
    python3 scripts/m199/measure.py time BEFORE NOW DIR         # two worktrees; three repeats
    python3 scripts/m199/measure.py again PLAIN BEFORE DIR      # step M189A's 35 losses; PLAIN is the base with plain.patch
    python3 scripts/m199/measure.py pack DIR                    # the records, compressed, into data/
    python3 scripts/m199/measure.py tables DIR                  # judges without Lean; DIR may be scripts/m199/data

Build `Cleap.Bridge.NegFind`, `Cleap.Bridge.M188Client` and `Cleap.Bridge.M171Client` in both worktrees first. JOBS is the number of processes. The programs that ask, judge and count are step M189A's."""

from __future__ import annotations

import importlib.util
import lzma
import math
import random
import re
import statistics
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SEED = 199


def step(name: str) -> Any:
    """A copy of step M189A's program with a name of its own."""
    path = HERE.parent / "m189a" / "measure.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


OLD, NEW = step("old"), step("new")
Row = tuple[tuple[int, ...], int]


@dataclass(frozen=True)
class Desk:
    """`linked` desks have `c, r` in place of guards."""

    name: str
    group: str
    end: str
    text: str

    @property
    def rows(self) -> list[Row]:
        return [(tuple(int(c) for c in cs.split(",")), int(k)) for x in self.text.split(";") for cs, k in [x.split(":")]]


def desks() -> list[Desk]:
    return [Desk(*x.split("\t")) for x in (HERE / "desks.in").read_text().splitlines()]


class Queries:
    """What step M189A's program asks of step M189's desks."""

    guard = staticmethod(OLD.QUERIES.guard)
    desks = staticmethod(desks)


PLAIN = NEW.declared


def declared(d: Desk) -> str:
    if d.group != "linked":
        return str(PLAIN(d))
    c, r = map(int, d.text.split(","))
    body = f"atom!(2 ≤ cap) &> atom!({c} * need + 1 ≤ {2 * c} * x0) &> atom!({2 * c} * x0 ≤ {c} * need + {r}) &> x0"
    return f"@[logic] def {d.name} : N :=\n  let need : N := free; let cap : N := free; let x0 : N := free\n  {body}\n#logic_graph {d.name} public need cap\n#logic_neg_table {d.name} rules [guardAtom, letFree, guardsClash]\n"


def nearest(a: Any, holds: bool) -> dict[str, int | None]:
    if not a.desk.startswith("linked"):
        return dict(OLD.nearest(a, holds))
    need, cap = a.point
    if a.name == "need":
        return {"more": need + 1 + need % 2, "less": None if need < 2 else need - 1 - need % 2} if holds and cap >= 2 else {"more": None, "less": None}
    return {"more": 2 if holds and need % 2 == 1 and cap < 2 else None, "less": None}


def asks(group: str) -> list[Any]:
    points = NEW.POINTS if group == "any" else NEW.POINTS[:1]
    return [NEW.Ask(group, d.name, p, n) for d in desks() if group == "any" or d.group != "linked" for p in points for n in NEW.NAMES]


NEW.HERE, NEW.QUERIES, NEW.POINTS = HERE, Queries, ((8, 4), (8, 1), (4, 1), (7, 1))
NEW.declared, NEW.nearest, NEW.asks = declared, nearest, asks
SETS = {"old": OLD, "common": NEW}


def draw(out: Path) -> None:
    dice = random.Random(SEED)
    lines = []

    def text(rows: list[Row]) -> str:
        return ";".join(",".join(map(str, cs)) + f":{k}" for cs, k in rows)

    for i in range(16):
        d, holds, shape = dice.randrange(1200, 9001), i % 2 == 0, ("two", "three", "mixed")[i % 3]
        e = dice.randrange(1200, 9001) if shape == "mixed" else d
        r = e + dice.randrange(e) if holds else dice.randrange(1, e)
        cs = (1, dice.randrange(2, 9), -1) if shape == "three" else (1, -1)
        lines.append((f"{shape}{i}", "common", "yes" if holds else "no", text([(tuple(d * c for c in cs), 1), (tuple(-e * c for c in cs), -r)])))
    for i in range(8):
        c, holds = dice.randrange(1200, 9001), i % 2 == 0
        lines.append((f"linked{i}", "linked", "yes" if holds else "no", f"{c},{c + dice.randrange(c) if holds else dice.randrange(1, c)}"))
    (HERE / "desks.in").write_text("".join("\t".join(x) + "\n" for x in lines))
    NEW.draw(out)


def each(out: Path) -> list[tuple[Any, Path]]:
    for name in SETS:
        (out / name).mkdir(parents=True, exist_ok=True)
    return [(m, out / name) for name, m in SETS.items()]


def slow() -> list[str]:
    """Step M189A's 35 losses, from its own records, the largest first."""
    then = middle(OLD, HERE.parent / "m189a" / "data")
    return sorted((k for k in {k for k, _ in then} if then[k, "now"] - then[k, "before"] > 100), key=lambda k: then[k, "before"] - then[k, "now"])


def again(plain: Path, before: Path, out: Path) -> None:
    """The 35 commands alone, with the search from before step M189A and with the command's."""
    some = [a for g in ("any", "value") for a in OLD.asks(g) if a.key in slow()]
    some.sort(key=lambda a: a.desk)
    for k in range(3):
        for side, worktree in (("plain", plain), ("before", before))[:: 1 if k % 2 == 0 else -1]:
            OLD.write(out / f"again-{side}-{k}.jsonl", OLD.lean(worktree, out / f"g-{side}-{k}.lean", OLD.items(some)))


def pack(out: Path) -> None:
    for path in sorted(p for name in SETS for p in (out / name).glob("*.jsonl")):
        if re.fullmatch(r"(any|value|m180a|m188a|time|again)-(before|now|plain)(-\d)?", path.stem):
            to = HERE / "data" / path.parent.name / f"{path.name}.xz"
            to.parent.mkdir(parents=True, exist_ok=True)
            to.write_bytes(lzma.compress(path.read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def middle(m: Any, out: Path) -> dict[tuple[str, str], float]:
    ms: dict[tuple[str, str], list[float]] = defaultdict(list)
    for s in m.SIDES:
        for k in range(3):
            for r in m.records(out, f"time-{s}-{k}"):
                ms[r["key"], s].append(r["us"] / 1000)
    return {k: statistics.median(x) for k, x in ms.items()}


def losses(out: Path) -> None:
    """Step M189A's 35 losses again: without the second search, with it, and with the tightened guards too."""
    keys = slow()
    pair: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for s in ("plain", "before"):
        for turn in range(3):
            for r in OLD.records(out / "old", f"again-{s}-{turn}"):
                pair[r["key"], s].append(r)
    whole = {(r["key"], s): r for s in OLD.SIDES for r in OLD.records(out / "old", f"time-{s}-0")}
    ms = middle(OLD, out / "old")

    def half(k: str, s: str) -> float:
        return float(statistics.median(r["us"] for r in pair[k, s])) / 1000

    print(f"## Step M189A's {len(keys)} losses, asked again\n\n  ms without and with the second search, one after the other | ms with it and with tightened guards too, in the long run | heartbeats: what the second search adds, and what tightening adds\n")
    totals: dict[bool, list[float]] = {True: [0.0] * 5, False: [0.0] * 5}
    for better in (False, True):
        for k in keys:
            if better is not (pair[k, "plain"][0]["text"] != pair[k, "before"][0]["text"]):
                continue
            row = [half(k, "plain"), half(k, "before"), ms[k, "before"], ms[k, "now"]]
            totals[better] = [a + b for a, b in zip(totals[better], [1, *row], strict=True)]
            print(f"  {k} | {row[0]:.0f}, {row[1]:.0f} | {row[2]:.0f}, {row[3]:.0f} | {(pair[k, 'before'][0]['beats'] / pair[k, 'plain'][0]['beats'] - 1) * 100:+.1f}%, {(whole[k, 'now']['beats'] / whole[k, 'before']['beats'] - 1) * 100:+.1f}%")
        n, *row = totals[better]
        print(f"  all {n:.0f} {'with' if better else 'without'} a better answer | {row[0]:.0f}, {row[1]:.0f} | {row[2]:.0f}, {row[3]:.0f}\n")
    print(f"  more than 100 ms slower again: {sum(half(k, 'before') - half(k, 'plain') > 100 for k in keys)} of {len(keys)}\n")


def split(out: Path) -> None:
    """Step M189A's commands by whether a guard has a common divisor. Where none has, `one_plain` proves that both sides ask the same searches, so what differs there is noise."""
    of = {d.name: max(math.gcd(*cs) for cs, _ in d.rows) for d in OLD.QUERIES.desks()}
    ms, beats = middle(OLD, out / "old"), {(r["key"], s): r["beats"] for s in OLD.SIDES for r in OLD.records(out / "old", f"time-{s}-0")}
    keys = {k for k, _ in ms}
    print("## Step M189A's commands with a common divisor, and the others\n")
    for name, some in ("with", {k for k in keys if of[k.split()[1]] > 1}), ("without", {k for k in keys if of[k.split()[1]] <= 1}):
        apart = sorted(ms[k, "now"] - ms[k, "before"] for k in some)
        print(f"  {name}: {len(some)} commands, before {sum(ms[k, 'before'] for k in some) / 1000:.1f} s, now {sum(ms[k, 'now'] for k in some) / 1000:.1f} s; heartbeats {(sum(beats[k, 'now'] for k in some) / sum(beats[k, 'before'] for k in some) - 1) * 100:+.1f}%;", f"apart by {apart[0]:.0f} to {apart[-1]:.0f} ms")
    for k in sorted(keys, key=lambda k: ms[k, "before"] - ms[k, "now"]):
        if (d := ms[k, "now"] - ms[k, "before"]) > 100:
            print(f"  {k}: {d:+.0f} ms, heartbeats {(beats[k, 'now'] / beats[k, 'before'] - 1) * 100:+.1f}%, common divisor {of[k.split()[1]]}")
    print()


def tables(out: Path) -> None:
    good = []
    for name, m in SETS.items():
        print(f"# {'Step M189A' if name == 'old' else 'New desks'}\n")
        good += [m.judged(out / name, "any"), m.judged(out / name, "value")]
        if name == "old":
            m.compared(out / name, "m180a")
            m.compared(out / name, "m188a")
        m.times(out / name)
    losses(out)
    split(out)
    if not all(good):
        sys.exit("STOP: a line is wrong or lost")


def main(args: list[str]) -> None:
    match args:
        case ["draw", d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            draw(Path(d).resolve())
        case ["ask", "before" | "now" as side, worktree, d]:
            for m, out in each(Path(d).resolve()):
                m.ask(side, Path(worktree).resolve(), out)
        case ["recorded", "before" | "now" as side, worktree, d]:
            OLD.recorded(side, Path(worktree).resolve(), each(Path(d).resolve())[0][1])
        case ["time", before, now, d]:
            for m, out in each(Path(d).resolve()):
                m.timed(Path(before).resolve(), Path(now).resolve(), out)
        case ["again", plain, before, d]:
            again(Path(plain).resolve(), Path(before).resolve(), each(Path(d).resolve())[0][1])
        case ["pack", d]:
            pack(Path(d).resolve())
        case ["tables", d]:
            tables(Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
