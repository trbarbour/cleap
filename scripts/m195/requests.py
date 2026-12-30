#!/usr/bin/env python3
"""Step M195: requests that no earlier step has measured, as lines for Runs.lean.

    requests.py OUT

Bakeries, exams and dense requests as in step M159's made.py, with other sizes and another seed."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m159"))
import made  # noqa: E402

if __name__ == "__main__":
    rng = random.Random("m195")
    out = [made.bakery(*b) for b in [(36, 12, 1951), (75, 20, 1952), (95, 12, 1953)]]
    out += [made.request(f"dense-{n}-{share}", made.dense(rng, n, share, 20)) for n, share in [(40, 60), (70, 95)]]
    out += [made.request("fill-50-20", made.fill(rng, 50, 20))]
    Path(sys.argv[1]).write_text("".join(line + "\n" for line in out), encoding="utf-8")
