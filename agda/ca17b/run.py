#!/usr/bin/env python3
"""Step CA17B: how many waiting choices each transition of a raise evaluates, in the compiled program
(doc/reports/REPORT-CA17B.md). Run by hand; the study's check covers agda/clients/CA17B and agda/test/refused/CA17B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca17b/run.py check'     1 minute

Three raises of m waiting choices are run to the end of the round: this step's, CA14G's, and one that takes the same number
of transitions as this step's but opens everything in the last. The driver leaves a line for each list cell when it is
evaluated and one for each state whose phase is known. Counts only; nothing is timed. Works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
ENGINES: Final[tuple[str, ...]] = ("in steps", "at once (CA14G)", "put off")
SIZES: Final[tuple[int, ...]] = (0, 1, 2, 1000)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca17b: {message}")


def cells(lines: Sequence[str]) -> list[int]:
    """How many cells were evaluated before each state's phase was known. The first state is the one after `raise`."""
    counts, now = list[int](), 0
    for line in lines:
        match line:
            case "cell":
                now += 1
            case "passed":
                counts.append(now)
                now = 0
            case _:
                fail(f"unexpected line {line!r}")
    if now:
        fail("cells were evaluated after the last state")
    return counts


def expected(engine: int, m: int) -> list[int]:
    """By hand: 2m transitions of the round follow the opening, and look at no cell."""
    if m == 0:
        # The mutant isn't meant for this case: it has no end-of-search test of its own, and spends one transition.
        return [0, 0] if engine == 2 else [0]
    opening = {0: [1] * m + [0], 1: [m], 2: [0] * m + [m]}[engine]
    return opening + [0] * (2 * m)


def check() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for part in ("src", "clients", "ca17b"):
            shutil.copytree(HERE / part, work / part)
        built = subprocess.run(["agda", "--compile", "Main.agda"], cwd=work / "ca17b", text=True, capture_output=True)
        if built.returncode:
            fail(f"the driver doesn't compile:\n{built.stdout}{built.stderr}")
        for engine, name in enumerate(ENGINES):
            for m in SIZES:
                run = subprocess.run([work / "ca17b" / "Main", str(engine), str(m)], text=True, capture_output=True, check=True)
                got, want = cells(run.stderr.splitlines()), expected(engine, m)
                if got != want:
                    fail(f"{name}, {m} choices: {got[:8]}... and not {want[:8]}...")
                print(f"{name:16} {m:5} choices: {len(got) - 1:5} transitions after the raise, at most {max(got):4} choices evaluated in one")


if __name__ == "__main__":
    if sys.argv[1:] != ["check"]:
        sys.exit(__doc__)
    check()
