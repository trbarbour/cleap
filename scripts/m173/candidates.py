#!/usr/bin/env python3
"""Step M173, afterwards: writes DIR/candidates.old, those of step M169's sets, and DIR/candidates.new, those of `strange`, for `Replay.lean`, from the requests and the records in DIR.

    candidates.py DIR"""
import sys
from pathlib import Path

from evidence import NEW, read


def main() -> None:
    where = Path(sys.argv[1])
    ms = read(where)
    rows = [line for name in dict.fromkeys(m.set_ for m in ms) for line in (where / "requests" / name).read_text().splitlines()]
    assert len(rows) == len(ms)
    for name, new in (("candidates.old", False), ("candidates.new", True)):
        (where / name).write_text("".join(line + "\n" for m, line in zip(ms, rows, strict=True) if m.truth == "n" and m.end == "r" and (m.set_ == NEW) == new))


if __name__ == "__main__":
    main()
