#!/usr/bin/env python3
"""Step M169: the streams for `m169`, as PROTOCOL.md describes them: those of step M160, and one set that no trial has seen.

    cases.py DIR"""
import importlib.util
import random
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
M160 = HERE.parent / "m160" / "cases.py"
SIZE = 500
EDITS = 16
Row = tuple[tuple[int, ...], int]
Request = tuple[str, int, list[Row]]


def load(path: Path) -> Any:
    spec = importlib.util.spec_from_file_location("m160_cases", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def unseen(able: Any) -> list[Request]:
    """3 to 6 unknowns, 5 to 10 rows of one to three unknowns, coefficients up to 5."""
    pick = random.Random(169)
    out: list[Request] = []
    for i in range(SIZE):
        n = pick.randint(3, 6)
        rows: list[Row] = []
        for _ in range(pick.randint(5, 10)):
            cs = [0] * n
            for a in pick.sample(range(n), pick.randint(1, 3)):
                cs[a] = pick.choice((-5, -4, -3, -2, -1, 1, 2, 3, 4, 5))
            rows.append(able((tuple(cs), pick.randint(-10, 10))))
        out.append((f"unseen-{i}", n, rows))
    return out


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(M160), str(out)], check=True)
    m160 = load(M160)
    m142 = m160.load(M160.parent.parent / "m142" / "cases.py")
    m125 = m142.M125
    pick = random.Random(1690)
    rs = [r for r in unseen(m142.able) if not any(map(m125.never, r[2]))]
    kinds: dict[str, list[str]] = {kind: [] for kind in ("turns", "seeds", "edit", "adds", "grow", "rise", "recast")}
    for i, r in enumerate(rs):
        other = next((q for q in [*rs[i + 1:], *rs[:i]] if q[1] == r[1]), r)[2]
        kinds["turns"].append(m142.turns(r, pick))
        kinds["seeds"].append(m142.seeds(r, pick))
        kinds["edit"].append(m125.stream(r, other, [k for _ in range(2) for k in pick.sample(m125.CLASSES, len(m125.CLASSES))], pick))
        kinds["adds"].append(m125.stream(r, other, ["add"] * EDITS, pick))
        kinds["grow"].append(m125.stream(r, other, ["add", "stronger"] * 4, pick))
        kinds["rise"].append(m125.stream(r, r[2], ["stronger"] * EDITS, pick))
        kinds["recast"].append(m160.recast(r, m125.show, m125.never, pick))
    for kind, texts in kinds.items():
        (out / f"unseen.{kind}").write_text("".join(texts))
    print(f"unseen: {len(rs)} streams of each kind")


if __name__ == "__main__":
    main()
