#!/usr/bin/env python3
"""Step M41: more requests for `m41`, in the form of `scripts/m30/cases.py`.

    cases.py DIR

  near      neighbours of the eleven requests without a result that step M30 leaves open in step M34's sets: one guard looser by 1 or by 3
  small2    40,000 systems drawn as step M34's set `small` is, from another seed (P)
  coupled2  40,000 as `coupled` (Q)
  wide2     20,000 as step M30's set `wide`: coefficients up to 5 and constants up to 20 (R)
  wider2    10,000 as `wider` (S)

The seeds and shapes of the last four were fixed after the finder, and the finder wasn't changed for them."""
import importlib.util
import sys
from collections.abc import Iterator
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

SHAPES = {"small2": m34.Shape("P", 50, 40000, (2, 3), (3, 4), 5, 10), "coupled2": m34.Shape("Q", 51, 40000, (3, 4), (3, 4), 5, 10, 1),
          "wide2": m34.Shape("R", 52, 20000, (3, 5), (4, 7), 5, 20), "wider2": m34.Shape("S", 53, 10000, (3, 5), (4, 7), 9, 40)}
LAST = "E:8912-loose5\t5\t0,0,-2,2,-1:3;-2,-1,1,0,-1:1;2,-2,1,1,1:-1;0,0,-1,0,-2:-3;1,-2,2,2,-2:-2;-2,2,2,-2,1:-4"


def near() -> Iterator[str]:
    ten = ["\t".join(t.split("\t")[:3]) for t in (HERE.parent / "m34" / "gained.tsv").open()]
    for text in [*ten, LAST]:
        name, n, guards = text.split("\t")
        rows = [g.split(":") for g in guards.split(";")]
        for i in range(len(rows)):
            for step in (1, 3):
                moved = ";".join(f"{cs}:{int(k) - step * (i == j)}" for j, (cs, k) in enumerate(rows))
                yield f"{name}@{i + 1}-{step}\tany\t{n}\t{moved}\n"


def main() -> None:
    out = Path(sys.argv[1])
    files = {"near": list(near())} | {name: [r.line() for r in m34.draw(shape)] for name, shape in SHAPES.items()}
    for name, lines in files.items():
        (out / f"{name}.in").write_text("".join(lines))
        print(f"{name}: {len(lines)} requests")


if __name__ == "__main__":
    main()
