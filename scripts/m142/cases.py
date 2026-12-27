#!/usr/bin/env python3
"""Step M142: the streams for `m142`, as PROTOCOL.md describes them, in the form of `scripts/m125/cases.py`.

    cases.py DIR [trial]

With `trial` only a few requests that are drawn for nothing else, to try the programs."""
import importlib.util
import random
import sys
from math import gcd
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SIZE = 500
BLOCKS = 4
Row = tuple[tuple[int, ...], int]
Request = tuple[str, int, list[Row]]


def m125() -> Any:
    spec = importlib.util.spec_from_file_location("m125_cases", HERE.parent / "m125" / "cases.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


M125: Any = m125()


def able(r: Row) -> Row:
    out: Row = M125.able(r)
    return out


def show(r: Row) -> str:
    out: str = M125.show(r)
    return out


def held(seed: int, size: int) -> list[Request]:
    """4 to 7 unknowns, 8 to 14 rows of two or three unknowns."""
    pick = random.Random(seed)
    out: list[Request] = []
    for i in range(size):
        n = pick.randint(4, 7)
        rows: list[Row] = []
        for _ in range(pick.randint(8, 14)):
            cs = [0] * n
            for a in pick.sample(range(n), pick.randint(2, 3)):
                cs[a] = pick.choice((-3, -2, -1, 1, 2, 3))
            rows.append(able((tuple(cs), pick.randint(-9, 9))))
        out.append((f"held-{i}", n, rows))
    return out


def seed_of(rows: list[Row], pick: random.Random) -> Row:
    """A row that follows from two others: their sum, divided and rounded."""
    (a, j), (b, k) = pick.sample(rows, 2) if len(rows) > 1 else (rows[0], rows[0])
    cs = tuple(x + y for x, y in zip(a, b, strict=True))
    g = gcd(*cs)
    return able((tuple(c // g for c in cs), -(-(j + k) // g)) if g else (cs, min(j + k, 0)))


def line(request: Request, edits: list[str]) -> str:
    name, n, rows = request
    return "\t".join([name, str(n), ";".join(map(show, rows)), *edits]) + "\n"


def turns(request: Request, pick: random.Random) -> str:
    """At one place: weaker, away, the row that is there now stronger, and then the old row again. The other one comes back at the end."""
    rows = request[2]
    edits: list[str] = []
    for _ in range(BLOCKS):
        p = pick.randrange(len(rows))
        old = rows[p]
        rest = [*rows[:p], *rows[p + 1:]]
        edits += [f"weaker@put@{p}@{show((old[0], old[1] - pick.randint(1, 2)))}", f"drop@drop@{p}"]
        q = min(p, len(rest) - 1)
        other = rest[q]
        edits += [f"stronger@put@{q}@{show(able((other[0], other[1] + pick.randint(1, 2))))}", f"replace@put@{q}@{show(old)}", f"back@add@{show(other)}"]
        rows = [*rest[:q], old, *rest[q + 1:], other]
    return line(request, edits)


def seeds(request: Request, pick: random.Random) -> str:
    """A row that follows comes at the end, another one gets weaker and is itself again, and the row at the end goes."""
    rows = request[2]
    edits: list[str] = []
    for _ in range(BLOCKS):
        p = pick.randrange(len(rows))
        cs, k = rows[p]
        edits += [f"seed@add@{show(seed_of(rows, pick))}", f"weaker@put@{p}@{show((cs, k - pick.randint(1, 2)))}", f"replace@put@{p}@{show(rows[p])}", f"drop@drop@{len(rows)}"]
    return line(request, edits)


def requests() -> dict[str, list[Request]]:
    return {name: rs[:SIZE] for name, rs in M125.requests().items()} | {"held": held(142, SIZE)}


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    pick = random.Random(1420)
    for name, rs in ({"trial": held(1, 40)} if sys.argv[2:] == ["trial"] else requests()).items():
        streams: dict[str, list[str]] = {"turns": [], "seeds": [], "edit": [], "grow": []}
        for i, r in enumerate(rs):
            if any(map(M125.never, r[2])):
                continue
            new = next((q for q in [*rs[i + 1:], *rs[:i]] if q[1] == r[1]), r)[2]
            streams["turns"].append(turns(r, pick))
            streams["seeds"].append(seeds(r, pick))
            streams["edit"].append(M125.stream(r, new, [k for _ in range(2) for k in pick.sample(M125.CLASSES, len(M125.CLASSES))], pick))
            streams["grow"].append(M125.stream(r, new, ["add", "stronger"] * 4, pick))
        for kind, texts in streams.items():
            (out / f"{name}.{kind}").write_text("".join(texts))
        print(f"{name}: {len(streams['turns'])} streams of each kind, {len(rs) - len(streams['turns'])} requests left out")


if __name__ == "__main__":
    main()
