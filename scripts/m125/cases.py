#!/usr/bin/env python3
"""Step M125: the streams for `m125`, as PROTOCOL.md describes them.

    cases.py DIR

A line: the name, the unknowns, the rows at the start, and the edits. An edit is its class and what it does: `add@ROW`, `drop@PLACE` or `put@PLACE@ROW`."""
import importlib.util
import random
import sys
from itertools import islice
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SIZE = 1000
Row = tuple[tuple[int, ...], int]
Request = tuple[str, int, list[Row]]
CLASSES = ("add", "drop", "back", "coefficient", "weaker", "stronger", "factor", "same")


def load(step: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_cases", HERE.parent / step / "cases.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def show(r: Row) -> str:
    return ",".join(map(str, r[0])) + f":{r[1]}"


def never(r: Row) -> bool:
    return min(r[0]) >= 0 and r[1] > 0


def able(r: Row) -> Row:
    """The row, or its nearest one that can hold."""
    return (r[0], 0) if never(r) else r


def later() -> list[Request]:
    pick = random.Random(125)
    out: list[Request] = []
    for i in range(SIZE):
        n = pick.randint(4, 6)
        rows: list[Row] = []
        for _ in range(pick.randint(6, 11)):
            cs = [0] * n
            for a in pick.sample(range(n), pick.randint(1, 3)):
                cs[a] = pick.choice((-4, -3, -2, -1, 1, 2, 3, 4))
            rows.append(able((tuple(cs), pick.randint(-9, 9))))
        out.append((f"later-{i}", n, rows))
    return out


def requests() -> dict[str, list[Request]]:
    drawn = load("m35").requests()
    sets: dict[str, list[Request]] = {name: [(r.name, r.unknowns, [(tuple(cs), k) for cs, k in r.guards]) for r in drawn[name][:SIZE]] for name in ("fresh", "unit", "sparse", "difference")}
    mixed: list[Request] = []
    for text in islice(load("m109").mixed(), SIZE):
        name, _, n, rows = text.rstrip("\n").split("\t")
        mixed.append((name, int(n), [(tuple(map(int, cs.split(","))), int(k)) for cs, k in (r.split(":") for r in rows.split(";"))]))
    return {**sets, "mixed": mixed, "later": later()}


def edit(kind: str, rows: list[Row], new: Row, gone: list[Row], pick: random.Random) -> tuple[str, list[Row]]:
    at = pick.randrange(len(rows))
    cs, k = rows[at]
    if kind == "drop" and len(rows) > 1:
        gone.append(rows[at])
        return f"drop@{at}", [*rows[:at], *rows[at + 1:]]
    if kind in ("add", "back"):
        r = new if kind == "add" else gone.pop() if gone else rows[0]
        return f"add@{show(r)}", [*rows, r]
    if kind == "coefficient":
        j = pick.randrange(len(cs))
        r = able((tuple(c + pick.choice((-1, 1)) if i == j else c for i, c in enumerate(cs)), k))
    elif kind == "weaker":
        r = (cs, k - pick.randint(1, 2))
    elif kind == "stronger":
        r = able((cs, k + pick.randint(1, 2)))
    elif kind == "factor":
        f = pick.randint(2, 3)
        r = (tuple(f * c for c in cs), f * k)
    else:
        r = (cs, k)
    return f"put@{at}@{show(r)}", [*rows[:at], r, *rows[at + 1:]]


def stream(request: Request, new: list[Row], kinds: list[str], pick: random.Random) -> str:
    name, n, rows = request
    fields = [name, str(n), ";".join(map(show, rows))]
    gone: list[Row] = []
    for kind in kinds:
        how, rows = edit(kind, rows, able(pick.choice(new)), gone, pick)
        fields.append(f"{kind}@{how}")
    return "\t".join(fields) + "\n"


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    pick = random.Random(1250)
    for name, rs in requests().items():
        edits, grow = [], []
        for i, r in enumerate(rs):
            if any(map(never, r[2])):
                continue
            new = next((q for q in [*rs[i + 1:], *rs[:i]] if q[1] == r[1]), r)[2]
            kinds = [k for _ in range(2) for k in pick.sample(CLASSES, len(CLASSES))]
            edits.append(stream(r, new, kinds, pick))
            grow.append(stream(r, new, ["add", "stronger"] * 4, pick))
        (out / f"{name}.edit").write_text("".join(edits))
        (out / f"{name}.grow").write_text("".join(grow))
        print(f"{name}: {len(edits)} streams of each kind, {len(rs) - len(edits)} requests left out")


if __name__ == "__main__":
    main()
