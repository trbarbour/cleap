#!/usr/bin/env bash
# Step M71 (doc/TASK-LEAN-AFTER-726.md): the counts in doc/reports/REPORT-M71.md. Outside the build and CI.
#   scripts/m71/run.sh DIR
# runs step M53's measurement, whose program gives every order with the solutions that it puts back, and compares these solutions. About a minute, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
"$here/../m53/run.sh" "$1" > "$1/m53.txt"
tail -1 "$1/m53.txt"
python3 -B "$here/measure.py" "$1"
