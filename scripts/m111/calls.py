#!/usr/bin/env python3
"""Step M111: how often the compiled ways call one step of a search, and the test. Needs valgrind.

    calls.py DIR        writes DIR/calls.tsv: the way, the size, the steps, the calls of the test

The test is called through a function value, so its boxed form counts. In `sameTest` and `provedTest` the compiler puts it into the other tests, and those calls aren't seen."""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
WAYS = re.findall(r'\("(\w+)", \w+\)', (HERE / "../../Cleap/Bridge/M111Share.lean").read_text())
assert len(WAYS) == 14


def calls(file: Path, function: str) -> int:
    """The calls of a function in callgrind's output. A name stands in full once and then by its number."""
    names: dict[str, str] = {}
    total, callee = 0, ""
    for x in file.read_text().splitlines():
        if m := re.fullmatch(r"c?fn=(\(\d+\))(?: (.*))?", x):
            if m[2]:
                names[m[1]] = m[2]
            if x.startswith("cfn="):
                callee = names[m[1]]
        elif x.startswith("calls=") and callee.endswith(f"M111Share_{function}"):
            total += int(x.split()[0].removeprefix("calls="))
    return total


def count(out: Path, way: str, n: int) -> str:
    file = out / f"callgrind.{way}.{n}"
    r = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={file}", str(HERE / ".lake/build/bin/m111"), way, str(n)], capture_output=True, text=True, check=True)
    assert r.stdout == f"{n}\n"
    return f"compiled\t{way}\t{n}\t{calls(file, 'step')}\t{calls(file, 'none7___boxed')}"


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    with ThreadPoolExecutor(4) as pool:
        lines = list(pool.map(lambda x: count(out, *x), [(w, n) for n in (200, 400) for w in WAYS]))
    (out / "calls.tsv").write_text("\n".join(lines) + "\n")
