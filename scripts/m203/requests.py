#!/usr/bin/env python3
"""Step M203: requests that no earlier step has measured, as lines for Runs.lean.

    requests.py new OUT      bakeries, dense and filled requests as in step M159's made.py, with other sizes and another seed
    requests.py large OUT    larger ones, to see where Lean's ordinary limits stop each command"""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m159"))
import made  # noqa: E402


def new() -> list[str]:
    rng = random.Random("m203")
    return [
        *(made.bakery(*b) for b in [(40, 12, 2031), (82, 20, 2032), (110, 12, 2033)]),
        *(made.request(f"dense-{n}-{share}", made.dense(rng, n, share, 20)) for n, share in [(44, 70), (84, 90)]),
        made.request("fill-60-24", made.fill(rng, 60, 24)),
    ]


def large() -> list[str]:
    return [*(made.bakery(days, 12, 2040 + days) for days in (160, 220, 300, 400)), *(made.exams(slots) for slots in (10, 11, 12))]


if __name__ == "__main__":
    which, out = sys.argv[1:]
    Path(out).write_text("".join(line + "\n" for line in {"new": new, "large": large}[which]()), encoding="utf-8")
