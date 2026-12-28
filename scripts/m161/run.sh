#!/usr/bin/env bash
# Step M161: the measurement behind doc/reports/REPORT-M161.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m161/run.sh DIR
# needs `lake build` first and an idle machine. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
[ -d "$out/sweep" ] || python3 -B make.py sweep "$out"
[ -d "$out/under" ] || python3 -B make.py under "$out"
python3 -B run.py "$out/sweep" 3 1
python3 -B run.py "$out/under" 3 1
python3 -B summary.py quiet "$out" > "$out/keys"
[ -d "$out/quiet" ] || python3 -B make.py quiet "$out" "$out/keys"
python3 -B run.py "$out/quiet" 1 1
python3 -B summary.py pack "$out"
python3 -B summary.py tables > recorded.txt
