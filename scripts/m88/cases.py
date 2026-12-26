#!/usr/bin/env python3
"""Step M88: the requests for `m88`, as PROTOCOL.md describes them: step M70's sets and the family that is bad for copies.

    cases.py DIR"""
import importlib.util
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", HERE.parent / step / f"{file}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def doubled(depth: int) -> str:
    """Unknown 0 is s_K. Then s_0, p_1, q_1, s_1, ..., q_K, in the order in which the chain takes them out."""
    n = 3 * depth + 1

    def row(at: dict[int, int], k: int) -> str:
        return ",".join(str(at.get(i, 0)) for i in range(n)) + f":{k}"

    def s(k: int) -> int:
        return 0 if k == depth else 3 * k + 1

    rows = [row({s(0): -1}, 1)]
    for k in range(1, depth + 1):
        p, q = 3 * k - 1, 3 * k
        rows += [row({s(k - 1): 1, p: -1}, 0), row({s(k - 1): 1, q: -1}, 0), row({p: 1, q: 1, s(k): -1}, 0)]
    rows.append(row({0: 1}, 1 - 2**depth))
    return f"doubled-{depth}\tany\t{n}\t{';'.join(rows)}\n"


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(HERE.parent / "m70" / "cases.py"), str(out)], check=True)
    (out / "doubled.in").write_text("".join(doubled(k) for k in range(1, 11)))
    print("doubled: 10 requests")


if __name__ == "__main__":
    main()
