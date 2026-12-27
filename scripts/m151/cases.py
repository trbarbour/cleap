#!/usr/bin/env python3
"""Step M151: the streams for `m151`, as PROTOCOL.md describes them: those of step M142, one more set, and one more kind.

    cases.py DIR"""
import importlib.util
import random
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
M142 = HERE.parent / "m142" / "cases.py"
SIZE = 500
RISES = 16
Row = tuple[tuple[int, ...], int]
Request = tuple[str, int, list[Row]]


def load(path: Path) -> Any:
    spec = importlib.util.spec_from_file_location("m142_cases", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def drawn(able: Any) -> list[Request]:
    """4 to 6 unknowns, 7 to 12 rows of one to three unknowns, and larger coefficients."""
    pick = random.Random(151)
    out: list[Request] = []
    for i in range(SIZE):
        n = pick.randint(4, 6)
        rows: list[Row] = []
        for _ in range(pick.randint(7, 12)):
            cs = [0] * n
            for a in pick.sample(range(n), pick.randint(1, 3)):
                cs[a] = pick.choice((-6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6))
            rows.append(able((tuple(cs), pick.randint(-12, 12))))
        out.append((f"drawn-{i}", n, rows))
    return out


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(M142), str(out)], check=True)
    m142 = load(M142)
    m125 = m142.M125
    pick = random.Random(1510)
    sets: dict[str, list[Request]] = {**m142.requests(), "drawn": drawn(m142.able)}
    for name, rs in sets.items():
        kinds = ("rise", "turns", "seeds", "edit", "grow") if name == "drawn" else ("rise",)
        streams: dict[str, list[str]] = {kind: [] for kind in kinds}
        for i, r in enumerate(rs):
            if any(map(m125.never, r[2])):
                continue
            streams["rise"].append(m125.stream(r, r[2], ["stronger"] * RISES, pick))
            if name == "drawn":
                new = next((q for q in [*rs[i + 1:], *rs[:i]] if q[1] == r[1]), r)[2]
                streams["turns"].append(m142.turns(r, pick))
                streams["seeds"].append(m142.seeds(r, pick))
                streams["edit"].append(m125.stream(r, new, [k for _ in range(2) for k in pick.sample(m125.CLASSES, len(m125.CLASSES))], pick))
                streams["grow"].append(m125.stream(r, new, ["add", "stronger"] * 4, pick))
        for kind, texts in streams.items():
            (out / f"{name}.{kind}").write_text("".join(texts))
        print(f"{name}: {len(streams['rise'])} streams of each kind")


if __name__ == "__main__":
    main()
