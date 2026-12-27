#!/usr/bin/env python3
"""Step M114: the streams for `m114`, as PROTOCOL.md describes them.

    cases.py DIR

A line: the name, the unknowns, the rows at the start, and the changes. A change is its class, `add`, `drop:PLACE` or `turn`, and all rows after it, with `@` between them."""
import importlib.util
import random
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
Row = tuple[tuple[int, ...], int]
Change = tuple[str, str, list[Row]]
Request = tuple[str, int, list[Row]]
CLASSES = ["bound", "weaker", "stronger", "drop", "new", "order", "factor"]


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def never(r: Row) -> bool:
    return r[1] > 0 and min(r[0]) >= 0


def show(rows: list[Row]) -> str:
    return ";".join(",".join(map(str, cs)) + f":{k}" for cs, k in rows)


def line(name: str, n: int, start: list[Row], changes: list[Change]) -> str:
    return "\t".join([name, str(n), show(start), *(f"{kind}@{how}@{show(rows)}" for kind, how, rows in changes)]) + "\n"


def bound(rows: list[Row], pick: random.Random) -> list[Row]:
    named = [abs(k) for _, k in rows if k]
    if not named:
        return rows
    p, by = pick.choice(named), pick.choice((-2, -1, 1, 2))
    return [(cs, k + by if k == p else k - by if k == -p else k) for cs, k in rows]


def round_(rows: list[Row], new: Row, pick: random.Random) -> list[Change]:
    out: list[Change] = []
    gone: Row | None = None
    kinds = CLASSES[:]
    pick.shuffle(kinds)
    for kind in kinds:
        at = pick.randrange(len(rows))
        cs, k = rows[at]
        how = "turn"
        if kind == "bound":
            rows = bound(rows, pick)
        elif kind == "stronger":
            rows = [*rows[:at], (cs, k + pick.randint(1, 2)), *rows[at + 1:]]
        elif kind == "weaker":
            rows = [*rows[:at], (cs, k - pick.randint(1, 2)), *rows[at + 1:]]
        elif kind == "order":
            rows = pick.sample(rows, len(rows))
        elif kind == "factor":
            f = pick.randint(2, 3)
            rows = [*rows[:at], (tuple(f * c for c in cs), f * k), *rows[at + 1:]]
        elif kind == "drop":
            gone, how = rows[at], f"drop:{at}"
            rows = [*rows[:at], *rows[at + 1:]]
        else:
            how = "add"
            rows = [new, *rows]
        out.append((kind, how, rows))
    assert gone
    return [*out, ("back", "add", [gone, *rows])]


def long(count: int) -> list[Request]:
    pick = random.Random(1140)
    out: list[Request] = []
    for i in range(count):
        n = pick.randint(6, 8)
        rows: list[Row] = []
        for _ in range(pick.randint(9, 13)):
            cs = [0] * n
            if pick.randrange(3):
                a, b = pick.sample(range(n), 2)
                cs[a], cs[b] = 1, -1
            else:
                for a in pick.sample(range(n), 3):
                    cs[a] = pick.choice((1, -1))
            rows.append((tuple(cs), pick.randint(-3, 3)))
        out.append((f"long:{i}", n, rows))
    return out


def requests() -> dict[str, list[Request]]:
    m35 = load("m35", "cases")

    def plain(rs: Any) -> list[Request]:
        return [(r.name, r.unknowns, [(tuple(cs), k) for cs, k in r.guards]) for r in rs]

    drawn = m35.requests()
    return {**{name: plain(drawn[name]) for name in ("fresh", "unit", "sparse", "difference")},
            "later": plain([*m35.few("P", 114, 1000, False), *m35.few("Q", 115, 1000, True)]), "long": long(1000)}


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    pick = random.Random(114)
    for name, rs in requests().items():
        lines = []
        for i, (key, n, rows) in enumerate(rs):
            if any(map(never, rows)):
                continue
            changes: list[Change] = []
            now = rows
            for turn in (1, 2):
                later = next((q for j in range(turn, len(rs)) if (q := rs[(i + j) % len(rs)])[1] == n), rs[i])
                changes += round_(now, pick.choice(later[2]), pick)
                now = changes[-1][2]
            lines.append(line(key, n, rows, changes))
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} streams, {len(rs) - len(lines)} left out")


if __name__ == "__main__":
    main()
