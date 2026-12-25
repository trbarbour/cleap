#!/usr/bin/env python3
"""Step CA11J: is the strict `join` a safe default on long paths (doc/reports/REPORT-CA11J.md, section 4)? Run by hand, three
minutes.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11j/deep.py'

Each request is run with the strict and the waiting `join` and must print what is computed here from the shape's description.
Then the stack is limited, and the smallest limit, as a power of two, under which the request still finishes is found. GHC's own
limit is 80% of the machine's memory, so a run that needs more stack than another is first of all one that needs more memory.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import ast
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
TIME_LIMIT: Final = 30          # seconds
MEMORY_LIMIT: Final = "4g"
STACKS: Final = tuple(2 ** k for k in range(12))       # megabytes

DEEP: Final = 1_000_000
REQUESTS: Final = (
    # The runtime's `search`, its copy, and the waiting one. The list looks each name up in all the others.
    *(f"{engine}{shape}{demand} 10000 10000" for shape in "rlxy" for demand in "sv" for engine in ("rr", "ls", "lw")),
    # A hundred times deeper, where the list would need hours.
    *(f"{engine}{shape}{demand} {DEEP} {DEEP}" for shape, demands in (("r", "s1v"), ("x", "sv"), ("y", "sv"), ("l", "s1"))
      for demand in demands for engine in ("ts", "tw")),
    # Fuel far above what is needed, and a tree that is wide and not deep.
    *(f"{engine}{request}" for request in ("rs 10000 1000000000000", "fs 20 20", "f1 20 20", "fv 20 20", "f1 40 40") for engine in ("ts", "tw")),
)
STOPPED: Final = frozenset({"tsf1 40 40"})             # 2^40 answers before the first can be seen


@dataclass(frozen=True)
class Run:
    end: str              # what was printed, or `time`, `stack`, `memory`
    seconds: float
    live: float           # megabytes, the most that a major collection found in use
    held: float           # megabytes, the most that the program had from the system


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11j: {message}")


def run(program: Path, request: str, stack: int | None = None) -> Run:
    limits = [f"-M{MEMORY_LIMIT}", *([f"-K{stack}m"] if stack else [])]
    with tempfile.NamedTemporaryFile("r") as numbers:
        try:
            done = subprocess.run([str(program), "+RTS", *limits, f"-t{numbers.name}", "--machine-readable", "-RTS"], input=request + "\n",
                                  capture_output=True, text=True, timeout=TIME_LIMIT)
        except subprocess.TimeoutExpired:
            return Run("time", TIME_LIMIT, 0, 0)
        text = numbers.read()
    if done.returncode != 0:
        for words, name in (("Stack space overflow", "stack"), ("Heap exhausted", "memory"), ("heap overflow", "memory")):
            if words.lower() in done.stderr.lower():
                return Run(name, 0, 0, 0)
        fail(f"'{request}' ended with {done.returncode}: {done.stderr[:300]}")
    seen = dict(ast.literal_eval(text[text.index("[("):]))
    return Run(done.stdout.strip(), float(seen["total_wall_seconds"]), int(seen["max_bytes_used"]) / 1e6, int(seen["max_mem_in_use_bytes"]) / 1e6)


def expected(request: str) -> str:
    """No search here. On a chain of n choices with fuel n or more nothing is cut, and the answers are 0 to n; with failures, 0."""
    name, n = request.split()[0], int(request.split()[1])
    shape, demand = name[2], name[3]
    last, first = {"r": (n, n), "l": (n, 0), "x": (0, 0), "y": (0, 0), "f": (2 ** n - 1, 0)}[shape]
    return {"s": "exhausted", "1": str(first), "v": f"{last * (last + 1) // 2} exhausted"}[demand]


def least_stack(program: Path, request: str) -> int:
    for stack in STACKS:
        if (end := run(program, request, stack).end) != "stack":
            if end != expected(request):
                fail(f"'{request}' with {stack} MB of stack ends with {end!r}")
            return stack
    fail(f"'{request}' needs more than {STACKS[-1]} MB of stack")


def row(program: Path, request: str) -> str:
    seen = run(program, request)
    if request in STOPPED:
        if seen.end not in ("time", "memory"):
            fail(f"'{request}' was expected to reach a limit, and printed {seen.end!r}")
        return f"{request:26} | stopped by the limit of {seen.end}"
    if seen.end != expected(request):
        fail(f"'{request}' ends with {seen.end!r}; expected {expected(request)!r}")
    return f"{request:26} | {seen.seconds:6.2f} | {seen.live:7.1f} | {seen.held:7.1f} | {least_stack(program, request):5}"


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca11j"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Deep.agda"],
                              cwd=root / "ca11j", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
        print("request                    |      s | live MB | held MB | stack MB, at most")
        with ThreadPoolExecutor(2) as pool:
            for line in pool.map(lambda request: row(root / "out" / "Deep", request), REQUESTS):
                print(line, flush=True)


if __name__ == "__main__":
    main()
