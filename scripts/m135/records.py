#!/usr/bin/env python3
"""Step M135: one line for each request, from a run's directory, and a reader for them.

    records.py pack DIR SETTING... > records.tsv
    records.py read records.tsv

A reply is `y` or `n` (the finder has a point, or a derivation), or the letters of `LETTERS` for the limits that were in the way. The columns `today` and `usual` have a reply, the microseconds and the thousands of
heartbeats; `usual` has the steps, divisors and rounds before them. `clock` has the microseconds of the timed runs, compiled and interpreted. The requests, points and derivations are not here: `run.sh` makes the same
ones again from the seed."""
import sys
from collections.abc import Iterator, Sequence
from itertools import groupby
from pathlib import Path

from summary import KINDS, Run, runs

LETTERS = {"divisors": "D", "skipped": "K", "rounds": "R", "steps": "S", "facts": "F", "archive": "A", "table-start": "B", "table-step": "T", "sum": "U", "final": "L"}


def reply(x: Run) -> str:
    if x.answered:
        return x.reply[0]
    return "".join(sorted({LETTERS[b] for b in x.barriers})) or ("late" if x.reply == "late" else "-")


def pack(out: Path, settings: Sequence[str]) -> Iterator[str]:
    assert settings[0] == "usual"
    yield "\t".join(["request", "today", "usual", "clock", *settings[1:]])
    for k in KINDS:
        found = [runs(out / f"{k}.{s}") for s in settings]
        compiled, interpreted = (runs(out / f"{k}.{how}") for how in ("compiled", "interpreted"))
        for i, t in enumerate(runs(out / f"{k}.today")):
            u = found[0][i]
            clock = f"{compiled[i].micros} {interpreted[i].micros}" if i < len(compiled) else "-"
            yield "\t".join([u.name, f"{reply(t)} {t.micros} {t.beats}", f"{reply(u)} {u.steps} {u.divisors} {u.rounds} {u.micros} {u.beats}", clock, *(reply(xs[i]) for xs in found[1:])])


def read(path: Path) -> None:
    head, *lines = [text.split("\t") for text in path.read_text().splitlines()]
    settings = ["usual", *head[4:]]
    for kind, some in groupby(lines, key=lambda c: c[0].split(":")[0]):
        rows = list(some)
        today = [c[1].split()[0] in "yn" for c in rows]
        print(f"{kind}: {len(rows)} requests, today's search answers {sum(today)}")
        usual = [c[2].split()[0] in "yn" for c in rows]
        for j, s in enumerate(settings):
            now = [c[2].split()[0] in "yn" if j == 0 else c[3 + j] in "yn" for c in rows]
            print(f"  {s:22} answers {sum(now):4} +{sum(a and not b for a, b in zip(now, usual, strict=True))} -{sum(b and not a for a, b in zip(now, usual, strict=True))}"
                  f"; today alone {sum(t and not a for t, a in zip(today, now, strict=True))}; neither {sum(not t and not a for t, a in zip(today, now, strict=True))}")


def main() -> None:
    match sys.argv[1:]:
        case ["pack", out, *settings]:
            print("\n".join(pack(Path(out), settings)))
        case ["read", path]:
            read(Path(path))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
