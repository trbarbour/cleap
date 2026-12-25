#!/usr/bin/env python3
"""Step CA14B: what does a compiled run demand? Compiles a copy of Main.agda and compares each case with the result
written here. Nothing in the checkout changes. From the repository's root:

    nix-shell agda/toolchain.nix --run "python3 agda/ca14b/demand.py"
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

AGDA = Path(__file__).resolve().parent.parent
DEMANDED = "the right child was demanded"
# The run makes two transitions, one for each request, and has its first answer. None of them looks at the right child.
EXPECTED: dict[str, str | None] = {  # None: the program must end with the error DEMANDED
    "stop": ". . 1. stopped",
    "earliest": "1.",
    "all": None,        # the child is really there
    "at-once": ". stopped",
    "two": ". 1. incomplete",     # two rounds of a driver that is given a number of rounds,
    "enough": None,               # and the number that is sure to be enough: it is counted before the first chunk
}


def main() -> int:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca14b"):
            shutil.copytree(AGDA / part, root / part)
        built = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca14b", capture_output=True, text=True)
        if built.returncode != 0:
            sys.exit(f"demand.py: the driver doesn't compile\n{built.stdout}{built.stderr}")
        # Agda leaves the proof of termination out of the program, and with it the work that it is about.
        wrong = 0
        loop = (root / "out" / "MAlonzo" / "Code" / "CA14B" / "Loop.hs").read_text()
        if not re.search(r"^d_accessible_\d+ = erased$", loop, re.MULTILINE):
            print("the proof of termination is in the program  NOT AS EXPECTED")
            wrong += 1
        for case, expected in EXPECTED.items():
            done = subprocess.run([root / "out" / "Main"], input=case, capture_output=True, text=True, timeout=60)
            if expected is None:
                right = done.returncode != 0 and DEMANDED in done.stderr
            else:
                right = done.returncode == 0 and done.stdout == expected
            wrong += not right
            print(f"{case}: {done.stdout!r}, {'demanded' if DEMANDED in done.stderr else 'not demanded'}{'' if right else '  NOT AS EXPECTED'}")
        return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
