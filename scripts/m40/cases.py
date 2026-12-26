#!/usr/bin/env python3
"""Step M40: one more set of requests for `m40`, in the form of `scripts/m34/cases.py`.

    cases.py DIR

  far      5,000 systems with 3 to 5 unknowns, 4 to 7 guards, coefficients from -5 to 5 and constants from -1000 to 1000 (L)

In the sets of step M34 the constants are small, and so are most solutions, which helps a search that begins at 0. Here they are not. A trial
with the seed 40 showed that boxes up to 255 are too small here, and so the boxes now go on to 65,535. After that this set was drawn, with another seed,
and neither a search nor a limit was changed."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]

import importlib.util  # noqa: E402

spec = importlib.util.spec_from_file_location("m34cases", HERE.parent / "m34" / "cases.py")
assert spec and spec.loader
m34 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

FAR = m34.Shape("L", 41, 5000, (3, 5), (4, 7), 5, 1000)


def main() -> None:
    requests = [r.line() for r in m34.draw(FAR)]
    (Path(sys.argv[1]) / "far.in").write_text("".join(requests))
    print(f"far: {len(requests)} requests")


if __name__ == "__main__":
    main()
