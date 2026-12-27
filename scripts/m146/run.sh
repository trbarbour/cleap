#!/usr/bin/env bash
# Step M146: the measurement behind doc/reports/REPORT-M146.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m146/run.sh DIR
# needs `lake build` first and an idle machine. Everything runs one after another. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
if [ ! -d "$out/commands" ]; then
  python3 -B ../m135/asked.py "$out" 1351 24
  python3 -B ask.py "$out"
fi
python3 -B lean.py "$out/commands" "$out/edges"
python3 -B summary.py pack "$out" > "$out/recorded.txt"
