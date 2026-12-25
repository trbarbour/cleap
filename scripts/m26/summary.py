#!/usr/bin/env python3
"""Step M26: the counts of a run, and its outcomes against the frozen `answers.tsv`.

    summary.py DIR WORK [--write]"""
import sys
from collections import Counter
from pathlib import Path
from statistics import median

from manifest import MANIFEST, WORK, requested, seek


def spread(xs: list[int]) -> str:
    return f"median {median(xs):.0f}, most {max(xs)}, in all {sum(xs)}" if xs else "-"


def main() -> None:
    lines, limit = seek(Path(sys.argv[1])), int(sys.argv[2])
    entries = [x.entry for x in lines]
    assert {e.system: e.before for e in entries} == requested(), "not the requests of step M17"
    print(f"{len(entries)} requests; step M17's outcomes: {dict(Counter(e.before for e in entries))}")
    for key, k in sorted(Counter((e.reply, e.before) for e in entries).items()):
        print(f"  {k:4}  {key[0]}, by step M17 {key[1]}")
    found = [x for x in lines if x.entry.numbers is not None]
    for reply in ("found", "missed", "spent"):
        some = [x for x in lines if x.entry.reply == reply]
        print(f"{reply}: sides {dict(sorted(Counter(x.entry.side for x in some).items(), key=lambda p: int(p[0].replace('-', '-1'))))}; "
              f"units {spread([x.entry.work for x in some])}; microseconds {spread([x.micros for x in some])}")
    print(f"unknowns of the systems with a point: {dict(sorted(Counter(x.unknowns for x in found).items()))}")
    print(f"recovered outputs: {dict(sorted(Counter(x.entry.output for x in found if x.entry.output is not None).items()))}")
    text = "".join(e.line() + "\n" for e in entries)
    if limit != WORK:
        print(f"a limit of {limit} units: not compared with answers.tsv")
    elif "--write" in sys.argv:
        MANIFEST.write_text(text)
        print("written: answers.tsv")
    else:
        assert MANIFEST.read_text() == text, "the outcomes differ from answers.tsv"
        print("the same as answers.tsv")


if __name__ == "__main__":
    main()
