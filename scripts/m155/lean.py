#!/usr/bin/env python3
"""Step M155: runs each Lean file of the directories, one process after another. `FILE.out` gets what it says, and `FILE.done` says that it came to its end. A file that has one is left out.

    lean.py DIR       # all of them
    lean.py DIR K     # every fourth, from the K-th on, for several processes side by side"""
import subprocess
import sys
from pathlib import Path

files = sorted(Path(sys.argv[1]).glob("*.lean"))
for file in files[int(sys.argv[2]) - 1::4] if sys.argv[2:] else files:
    if (done := file.with_suffix(".done")).exists():
        continue
    with file.with_suffix(".out").open("w") as out:
        code = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(file)], cwd=Path(__file__).resolve().parent, stdout=out, check=False).returncode
    if code:
        sys.exit(f"{file}: {file.with_suffix('.out').read_text()[-3000:]}")
    done.touch()
