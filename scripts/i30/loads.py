#!/usr/bin/env python3
"""Step I30: which compiled modules do the repository's commands really open? Compared with what the census says `lake test` loads.

    scripts/i30/loads.py TREE       TREE: a checkout, built with `lake build`. Needs strace, and Lean 4.36.0 on the PATH; exit 1 at a difference
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census as cs     # noqa: E402

OPENED: Final = re.compile(r'\.lake/build/lib/lean/([^"]*)\.olean"')


def opened(tree: str, program: str) -> frozenset[str]:
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp, "trace")
        subprocess.run(["lake", "env", "strace", "-f", "-e", "trace=open,openat", "-o", str(log), f".lake/build/bin/{program}"], cwd=tree, check=True, stdout=subprocess.DEVNULL)
        with log.open(errors="replace") as lines:
            return frozenset(m[1] + ".lean" for line in lines if "ENOENT" not in line and (m := OPENED.search(line)))


def main() -> int:
    [tree] = sys.argv[1:]
    c = cs.census(cs.read_tree(tree, "HEAD"))
    built = {r.path for r in c.rows if r.build == "default"}
    said = {r.path for r in c.rows if r.loaded}
    test, coverage = opened(tree, "audit"), opened(tree, "coverage")
    print(f"built by default: {len(built)}; `lake test` opens {len(test)}, the census says {len(said)}; coverage opens {len(coverage)}")
    for what, some in (("said, not opened by lake test", said - test), ("opened by lake test, not said", test - said), ("built, not opened by coverage", built - coverage)):
        print(f"{what}: {', '.join(sorted(some)) or 'none'}")
    return int(said != test)


if __name__ == "__main__":
    sys.exit(main())
