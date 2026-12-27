#!/usr/bin/env python3
"""Step M135: today's search on each request of a file, in a process of its own with a time limit.

    tables.py PROGRAM FILE SECONDS JOBS

prints the lines of `m135 table`, in the order of the file. A request that took too long, or ended its process, is `late` or `failed` there."""
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def ask(program: Path, folder: Path, i: int, request: str, seconds: float) -> str:
    path = folder / f"{i}.in"
    path.write_text(request + "\n")
    name = request.split("\t")[0]
    blank = "\t".join(["-"] * 7)
    try:
        done = subprocess.run([program, "table", path], capture_output=True, text=True, check=False, timeout=seconds)
    except subprocess.TimeoutExpired:
        return f"{name}\tlate\t{blank}"
    return done.stdout.strip() if done.returncode == 0 else f"{name}\tfailed\t{blank}"


def main() -> None:
    program, source, seconds, jobs = Path(sys.argv[1]), Path(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    requests = source.read_text().splitlines()
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(jobs) as pool:
        for text in pool.map(lambda x: ask(program, Path(folder), x[0], x[1], seconds), enumerate(requests)):
            print(text, flush=True)


if __name__ == "__main__":
    main()
