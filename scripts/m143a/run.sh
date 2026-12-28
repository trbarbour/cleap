#!/usr/bin/env bash
# Step M143A: the measurement behind doc/reports/REPORT-M143A.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m143a/run.sh DIR
# needs `lake build` first and an idle machine. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
[ -d "$out/sweep" ] || python3 -B make.py sweep "$out"
python3 -B run.py "$out/sweep" 3 1
python3 -B summary.py quiet "$out" > "$out/keys"
[ -d "$out/quiet" ] || python3 -B make.py quiet "$out" "$out/keys"
[ -d "$out/files" ] || python3 -B make.py files "$out"
python3 -B run.py "$out/files" 1 5
python3 -B run.py "$out/quiet" 1 1
[ -d "$out/pair" ] || python3 -B make.py pair "$out"
python3 -B run.py "$out/pair" 1 1
python3 -B summary.py pack "$out"
python3 -B summary.py tables > recorded.txt
