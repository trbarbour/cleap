#!/usr/bin/env python3
"""Step M124: the requests, as PROTOCOL.md describes them.

    held.py DIR

`old-*` are step M106's requests (seed 1060), with the 24 points that dividing loses. The others are new (seed 1240): step M106's five kinds, and `plain`, where no guard has a common divisor."""
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m106")]
from cases import SETS, Rows, line, primitive, system  # type: ignore[import-not-found,unused-ignore]  # noqa: E402


def plain(rnd: random.Random) -> tuple[int, Rows]:
    made: tuple[int, Rows] = system(rnd, lambda n: primitive(rnd, n, 5), 12)
    return made


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for prefix, seed in (("old-", 1060), ("", 1240)):
        for i, (name, (make, count)) in enumerate(SETS.items()):
            rnd = random.Random(1000 * seed + i)
            (out / f"{prefix}{name}.in").write_text("".join(line(f"{prefix}{name}:{j}", *make(rnd)) for j in range(count)))
    rnd = random.Random(1240999)
    (out / "plain.in").write_text("".join(line(f"plain:{j}", *plain(rnd)) for j in range(3000)))


if __name__ == "__main__":
    main()
