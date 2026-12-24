#!/usr/bin/env python3
"""Step M14: run a command within a limit on its address space, and say on standard error how long it took, how it ended, and how much
memory it had at most. Usage: peak.py MEGABYTES SECONDS COMMAND..."""
import resource
import subprocess
import sys
import time


def main() -> None:
    limit, seconds, command = int(sys.argv[1]) << 20, float(sys.argv[2]), sys.argv[3:]
    start = time.monotonic()
    try:
        code = str(subprocess.run(command, timeout=seconds, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (limit, limit))).returncode)
    except subprocess.TimeoutExpired:
        code = "timeout"
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    print(f"{' '.join(command[1:])}\texit {code}\t{time.monotonic() - start:.1f} s\t{peak} MB", file=sys.stderr)


main()
