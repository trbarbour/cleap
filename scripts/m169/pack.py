#!/usr/bin/env python3
"""Step M169: makes a trace smaller. The ways of a stream and a rate stand one after the other and mostly do the same, so what is as in the line before is written `=`. `unpack` undoes it, and `evidence.py` reads traces through it.

    m169 trace … | pack.py | xz > trace.tsv.xz"""
import sys
from collections.abc import Iterable, Iterator

MOMENTS = 6
"""The field with what happened at each moment; the next one has the edits."""


def pack(rows: Iterable[list[str]]) -> Iterator[list[str]]:
    before: list[str] = []
    edits: str | None = None
    for row in rows:
        now = row[MOMENTS].split(" ")
        same = row[MOMENTS + 1] == edits
        if len(before) != len(now):
            before = [""] * len(now)
        yield [*row[:MOMENTS], " ".join("=" if a == b else a for a, b in zip(now, before, strict=True)), "=" if same else row[MOMENTS + 1]]
        before, edits = now, row[MOMENTS + 1]


def unpack(rows: Iterable[list[str]]) -> Iterator[list[str]]:
    before: list[str] = []
    edits = ""
    for row in rows:
        now = row[MOMENTS].split(" ")
        if "=" in now:
            now = [b if a == "=" else a for a, b in zip(now, before, strict=True)]
        edits = edits if row[MOMENTS + 1] == "=" else row[MOMENTS + 1]
        yield [*row[:MOMENTS], " ".join(now), edits]
        before = now


def main() -> None:
    packed: list[list[str]] = []
    group: list[list[str]] = []

    def flush() -> None:
        packed[:] = pack(group)
        assert list(unpack(packed)) == group, "nothing is lost"
        sys.stdout.writelines("\t".join(row) + "\n" for row in packed)
        group.clear()

    for line in sys.stdin:
        row = line.rstrip("\n").split("\t")
        if group and row[:5] != group[0][:5]:
            flush()
        group.append(row)
    if group:
        flush()


if __name__ == "__main__":
    main()
