#!/usr/bin/env python3
"""Runs a command, and prints the peak of its resident memory in KiB."""
import resource
import subprocess
import sys

subprocess.run(sys.argv[1:], check=True)
print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
