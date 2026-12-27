"""Step M107: the lines of `Runs.lean` compared, one table for what is said and what is accepted, and one for the times."""

import sys
from pathlib import Path
from typing import Final, NamedTuple

COPIES: Final = ["now", "depth", "reading", "place", "numbers", "narrow"]
PLACE: Final = {"first": "line 0 is the first", "second": "line 1 is the first", "end": "every line follows", "disabled": "doesn't have the rule"}


class Run(NamedTuple):
    median: int
    largest: int
    accepted: bool
    said: str


def kind(tag: str, r: Run) -> str:
    """What a client learns: accepted, the reason, the place, or neither."""
    if r.accepted:
        assert not r.said, tag
        return "yes"
    if "this evidence is refused" not in r.said:
        return "kernel" if "(kernel)" in r.said else "lost"
    want = PLACE.get(tag.split("-")[0])
    assert want is None or want in r.said, f"{tag}: another place: {r.said}"
    return "place" if "can't be shown" in r.said else "reason"


def main() -> None:
    runs: dict[str, dict[str, Run]] = {}
    edges: list[list[str]] = []
    for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
        parts = line.split("\t")
        if parts[0] == "edge":
            edges.append(parts[1:])
            continue
        assert len(parts) == 6, line
        tag, copy, median, largest, there, said = parts
        assert copy not in runs.setdefault(tag, {}), line
        runs[tag][copy] = Run(int(median), int(largest), there == "yes", said)
    for tag, row in runs.items():
        assert list(row) == COPIES, tag
    print(f"{len(runs)} requests")
    print("yes: accepted. reason: refused with the reason. place: only the line. kernel: the kernel's depth limit. lost: Lean's depth limit")
    print(f"{'':18}" + "".join(f"{c:>9}" for c in COPIES) + "   median (largest) ms")
    for tag, row in runs.items():
        times = "  ".join(f"{r.median / 1000:.0f} ({r.largest / 1000:.0f})" for r in row.values())
        print(f"{tag:18}" + "".join(f"{kind(tag, r):>9}" for r in row.values()) + f"   {times}")
    for copy in COPIES[1:]:
        differ = [t for t, row in runs.items() if row[copy].accepted != row["now"].accepted]
        print(f"accepted by {copy} and not by now, or the other way: {', '.join(differ) or 'none'}")
        both = [t for t, row in runs.items() if row[copy].said == row["reading"].said]
        print(f"  the same words as reading: {len(both)} of {len(runs)}")
    for what in dict.fromkeys(e[1] for e in edges):
        print(f"largest number up to 20,000, {what}: " + ", ".join(f"{e[0]} {e[2]}" for e in edges if e[1] == what))


if __name__ == "__main__":
    main()
