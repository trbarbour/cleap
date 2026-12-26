#!/usr/bin/env python3
"""Step M83: the second look, as PROTOCOL.md describes it under "After the first run".

    again.py DIR"""
import sys
from pathlib import Path

from summary import HELD, OPEN, SETS, m46

WAYS = (OPEN, "64+64", "64+128", "128+128")
SMALL = ("m33", "m45", "parts", "scaled", "tens", "thousands")


def main() -> None:
    where = Path(sys.argv[1])
    total: dict[str, dict[str, int]] = {"small numbers": dict.fromkeys(WAYS, 0), "long numbers": dict.fromkeys(WAYS, 0)}
    runs: dict[str, list[int]] = {way: [0] * 7 for way in WAYS}
    lost = held = 0
    for name in SETS[1:]:
        asked = m46.requests(where / f"{name}.in")
        line = []
        for way in WAYS:
            here = [m46.read(where / "again" / f"{name}.{way}.{k}", asked) for k in range(7)]
            first = m46.read(where / f"{name}.{way}.1", asked)
            assert all(x._replace(micros=0) == y._replace(micros=0) for run in here for x, y in zip(run, first, strict=True)), f"{name}, {way}: another result"
            micros = sum(sorted(x.micros for x in xs)[3] for xs in zip(*here, strict=True))
            total["small numbers" if name in SMALL else "long numbers"][way] += micros
            for k, run in enumerate(here):
                runs[way][k] += sum(x.micros for x in run)
            line.append(f"{way} {micros}")
        print(f"{name}, microseconds:", ", ".join(line))
        base, more = m46.read(where / f"{name}.{OPEN}.1", asked), m46.read(where / "again" / f"{name}.128+256.0", asked)
        gone = [r.name.split()[0] for x, y, r in zip(base, more, asked, strict=True) if x.answered and not y.answered]
        assert all({x.reply, y.reply} != {"excluded", "point"} for x, y in zip(base, more, strict=True)), f"{name}: a contradiction"
        lost += len(gone)
        held += len(gone) if name in HELD else 0
        if gone:
            print(f"  128+256 loses {len(gone)}:", *gone[:5])
    for group, sums in total.items():
        print(f"{group}:", {way: f"{t} ({100 * t / sums[OPEN] - 100:+.1f}%)" for way, t in sums.items()})
    print("each run, seconds:", {way: [round(t / 1e6, 1) for t in ts] for way, ts in runs.items()})
    print(f"128+256 loses {lost}, of them held out {held}")


if __name__ == "__main__":
    main()
