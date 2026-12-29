#!/usr/bin/env python3
"""Step M176: requests that no earlier step has measured, as lines for Runs.lean.

    requests.py held|limits OUT

`held`: bakeries, exams and dense requests as in step M159's made.py, with other sizes and another seed. `limits`: bakeries and exams that grow until today's command stops at one of Lean's ordinary limits."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m159"))
import made  # noqa: E402


def held() -> list[str]:
    rng = random.Random("m176")
    out = [made.bakery(*b) for b in [(24, 12, 176), (48, 20, 177), (60, 12, 178), (80, 24, 179), (100, 20, 180)]]
    out += [made.exams(9)]
    out += [made.request(f"dense-{n}-{share}", made.dense(rng, n, share, 20)) for n in (9, 28, 56, 90) for share in (8, 40, 95)]
    return out + [made.request(f"fill-{n}-{lines}", made.fill(rng, n, lines)) for n, lines in [(26, 25), (60, 14)]]


def limits() -> list[str]:
    return [made.bakery(days, 20, 200 + days) for days in (120, 140, 160, 180, 220, 260)] + [made.exams(slots) for slots in (10, 11)]


if __name__ == "__main__":
    Path(sys.argv[2]).write_text("".join(line + "\n" for line in {"held": held, "limits": limits}[sys.argv[1]]()), encoding="utf-8")
