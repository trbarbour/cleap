#!/usr/bin/env python3
"""Step M133: the requests for `m133`, as PROTOCOL.md describes them, in the form of `scripts/m30/cases.py`.

    cases.py DIR"""
import importlib.util
import subprocess
import sys
from itertools import islice
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
OLD = {"near": ("near", 114), "near2": ("near2", 54), "coupled": ("coupled", 1000), "small": ("small", 1000), "crowded": ("crowded", 200)}


def drawn() -> dict[str, list[str]]:
    """The new sets."""
    sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
    spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
    assert spec and spec.loader
    m34: Any = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m34)
    shapes = {"units": m34.Shape("U", 1331, 1000, (3, 5), (4, 7), 1, 5), "twos": m34.Shape("V", 1332, 1000, (3, 5), (4, 7), 2, 5),
              "nines": m34.Shape("W", 1333, 1000, (3, 4), (3, 5), 9, 40), "sixties": m34.Shape("X", 1334, 300, (3, 4), (3, 5), 60, 200)}
    return {name: [r.line() for r in m34.draw(shape)] for name, shape in shapes.items()}


def main() -> None:
    out = Path(sys.argv[1])
    old = out / "old"
    old.mkdir(parents=True, exist_ok=True)
    for step in ("m30", "m34", "m41", "m51"):
        subprocess.run([sys.executable, "-B", str(HERE.parent / step / "cases.py"), str(old)], check=True, stdout=subprocess.DEVNULL)
    sets = {name: list(islice((old / f"{file}.in").open(), size)) for name, (file, size) in OLD.items()} | drawn()
    for name, lines in sets.items():
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
