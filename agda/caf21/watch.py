#!/usr/bin/env python3
"""The memory of Agda's processes while agda/scripts/check.sh runs on this machine: watch.py OUT (step CAF21).

Twice a second it reads /proc for every process named `agda` in a directory `group-NAME`, which is how the script calls the copy that
each study directory is checked in. One line for each such process and moment: seconds, NAME, process, MB now, MB at most so far.
And one line `-` for the machine: MB in use. It stops when the file OUT.stop exists. It changes nothing else.
"""
from __future__ import annotations

import re
import sys
import time
from pathlib import Path


def field(text: str, name: str) -> int:
    m = re.search(rf"^{name}:\s+(\d+) kB$", text, re.M)
    return int(m[1]) if m else 0


def main() -> int:
    out = Path(sys.argv[1])
    stop, begin = Path(f"{out}.stop"), time.monotonic()
    with out.open("w", encoding="utf-8", buffering=1 << 16) as f:
        while not stop.exists():
            now = time.monotonic() - begin
            for p in Path("/proc").iterdir():
                if not p.name.isdigit():
                    continue
                try:
                    status = (p / "status").read_text()
                    group = re.search(r"/group-([^/]+)", str((p / "cwd").readlink()))
                except OSError:         # it has ended meanwhile
                    continue
                if group and re.search(r"^Name:\s+\.?agda", status):
                    f.write(f"{now:.1f}\t{group[1]}\t{p.name}\t{field(status, 'VmRSS') / 1024:.0f}\t{field(status, 'VmHWM') / 1024:.0f}\n")
            info = Path("/proc/meminfo").read_text()
            f.write(f"{now:.1f}\t-\t-\t{(field(info, 'MemTotal') - field(info, 'MemAvailable')) / 1024:.0f}\t\n")
            time.sleep(max(0.0, begin + now + 0.5 - time.monotonic()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
