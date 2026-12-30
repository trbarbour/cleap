#!/usr/bin/env python3
"""The whole life of each Agda process while agda/scripts/check.sh runs on this machine: lives.py OUT (step CAF22).

CAF21's watch.py knows the directory of a process, and this also the file that it was started for. Five times a second it reads /proc for
every process named `agda` in a directory `group-NAME`. When OUT.stop exists it writes one line for each: directory, file, second of the first
and of the last sight, MB at most. A log can't show this: Agda says when it begins a module, and nothing when it ends one.
"""
from __future__ import annotations

import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Life:
    group: str
    file: str
    first: float
    last: float
    peak: int


def look(p: Path) -> tuple[str, str, int] | None:
    """Directory, file and peak in MB of an Agda process of a study directory."""
    try:
        status, place, words = (p / "status").read_text(), str((p / "cwd").readlink()), (p / "cmdline").read_bytes().split(b"\0")
    except OSError:         # it has ended meanwhile
        return None
    group, peak = re.search(r"/group-([^/]+)", place), re.search(r"^VmHWM:\s+(\d+) kB$", status, re.M)
    files = [w.decode() for w in words if w.endswith(b".agda")]
    if not (group and peak and files and re.search(r"^Name:\s+\.?agda", status)):
        return None
    return group[1], files[-1], round(int(peak[1]) / 1024)


def main() -> int:
    out = Path(sys.argv[1])
    stop, begin, lives = Path(f"{out}.stop"), time.monotonic(), dict[str, Life]()
    while not stop.exists():
        now = time.monotonic() - begin
        for p in Path("/proc").iterdir():
            if p.name.isdigit() and (seen := look(p)):
                group, file, peak = seen
                life = lives.setdefault(f"{p.name} {file}", Life(group, file, now, now, peak))
                life.last, life.peak = now, max(life.peak, peak)
        time.sleep(max(0.0, begin + now + 0.2 - time.monotonic()))
    out.write_text("".join(f"{x.group}\t{x.file}\t{x.first:.1f}\t{x.last:.1f}\t{x.peak}\n" for x in lives.values()), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
