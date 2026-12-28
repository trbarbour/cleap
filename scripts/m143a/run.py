#!/usr/bin/env python3
"""Step M143A: runs each Lean file of a directory, JOBS at a time, ROUNDS times. `FILE.k.out` gets what it says, and `FILE.k.done` says that it came to its end. A run that has one is left out.

    run.py DIR JOBS ROUNDS"""
from __future__ import annotations

import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run(job: tuple[Path, int]) -> str | None:
    file, k = job
    out, done = file.with_suffix(f".{k}.out"), file.with_suffix(f".{k}.done")
    if done.exists():
        return None
    with out.open("w") as f:
        code = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(file)], cwd=HERE, stdout=f, check=False).returncode
    if code:
        return f"{file}: {out.read_text()[-2000:]}"
    done.touch()
    return None


def main(directory: str, jobs: str, rounds: str) -> None:
    files = sorted(Path(directory).resolve().glob("*.lean"))
    with ThreadPoolExecutor(int(jobs)) as pool:
        failed = [x for x in pool.map(run, [(f, k) for k in range(int(rounds)) for f in files]) if x]
    if failed:
        sys.exit("\n".join(failed))


if __name__ == "__main__":
    main(*sys.argv[1:])
