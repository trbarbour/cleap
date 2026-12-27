#!/usr/bin/env python3
"""Step M101: the requests for `m101`: those of step M88, unchanged.

    cases.py DIR"""
import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    subprocess.run([sys.executable, "-B", str(Path(__file__).resolve().parent.parent / "m88" / "cases.py"), sys.argv[1]], check=True)
