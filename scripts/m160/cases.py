#!/usr/bin/env python3
"""Step M160: the streams for `m160`, as PROTOCOL.md describes them: those of step M151, one more set, and two more kinds.

    cases.py DIR"""
import importlib.util
import random
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
M151 = HERE.parent / "m151" / "cases.py"
SIZE = 500
EDITS = 16
SETS = ("fresh", "unit", "sparse", "difference", "mixed", "later", "held", "drawn", "coarse")
Row = tuple[tuple[int, ...], int]
Request = tuple[str, int, list[Row]]


def load(path: Path) -> Any:
    spec = importlib.util.spec_from_file_location("m151_cases", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def coarse(able: Any) -> list[Request]:
    """3 to 5 unknowns, 6 to 10 rows of two or three unknowns, and no coefficient 1 or -1. So conditions on remainders are common."""
    pick = random.Random(160)
    out: list[Request] = []
    for i in range(SIZE):
        n = pick.randint(3, 5)
        rows: list[Row] = []
        for _ in range(pick.randint(6, 10)):
            cs = [0] * n
            for a in pick.sample(range(n), pick.randint(2, 3)):
                cs[a] = pick.choice((-6, -4, -3, -2, 2, 3, 4, 6))
            rows.append(able((tuple(cs), pick.randint(-12, 12))))
        out.append((f"coarse-{i}", n, rows))
    return out


def recast(request: Request, show: Any, never: Any, pick: random.Random) -> str:
    """16 edits. Three of four times a row is written with a factor and larger coefficients, so that it says at least as much with other numbers. If it couldn't hold then, it gets the factor alone. The fourth time it gets
    weaker."""
    name, n, rows = request
    rows = list(rows)
    fields = [name, str(n), ";".join(map(show, rows))]
    for step in range(EDITS):
        at = pick.randrange(len(rows))
        cs, k = rows[at]
        if step % 4 == 3:
            kind, new = "weaker", (cs, k - pick.randint(1, 2))
        else:
            f = pick.randint(1, 2) if max(map(abs, cs)) < 50 else 1
            more: Row = (tuple(f * c + pick.choice((0, 0, 1)) for c in cs), f * k + pick.randint(0, 1))
            kind, new = "recast", (tuple(f * c for c in cs), f * k) if never(more) else more
            assert new[1] >= f * k and all(d >= f * c for c, d in zip(cs, new[0], strict=True)), "the new row says at least as much"
        rows[at] = new
        fields.append(f"{kind}@put@{at}@{show(new)}")
    return "\t".join(fields) + "\n"


def read(path: Path) -> list[Request]:
    """The requests of a file of streams."""
    out: list[Request] = []
    for text in path.read_text().splitlines():
        name, n, rows, *_ = text.split("\t")
        out.append((name, int(n), [(tuple(map(int, cs.split(","))), int(k)) for cs, k in (r.split(":") for r in rows.split(";"))]))
    return out


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(M151), str(out)], check=True)
    m142 = load(M151).load(M151.parent.parent / "m142" / "cases.py")
    m125 = m142.M125
    pick = random.Random(1600)
    new = [r for r in coarse(m142.able) if not any(map(m125.never, r[2]))]
    for name in SETS:
        rs = new if name == "coarse" else read(out / f"{name}.edit")
        kinds: dict[str, list[str]] = {"adds": [], "recast": []}
        if name == "coarse":
            kinds.update({kind: [] for kind in ("turns", "seeds", "edit", "grow", "rise")})
        for i, r in enumerate(rs):
            other = next((q for q in [*rs[i + 1:], *rs[:i]] if q[1] == r[1]), r)[2]
            kinds["adds"].append(m125.stream(r, other, ["add"] * EDITS, pick))
            kinds["recast"].append(recast(r, m125.show, m125.never, pick))
            if name == "coarse":
                kinds["turns"].append(m142.turns(r, pick))
                kinds["seeds"].append(m142.seeds(r, pick))
                kinds["edit"].append(m125.stream(r, other, [k for _ in range(2) for k in pick.sample(m125.CLASSES, len(m125.CLASSES))], pick))
                kinds["grow"].append(m125.stream(r, other, ["add", "stronger"] * 4, pick))
                kinds["rise"].append(m125.stream(r, r[2], ["stronger"] * EDITS, pick))
        for kind, texts in kinds.items():
            (out / f"{name}.{kind}").write_text("".join(texts))
        print(f"{name}: {len(rs)} streams of each kind")


if __name__ == "__main__":
    main()
