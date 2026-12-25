#!/usr/bin/env bash
# Step M35 (doc/TASK-LEAN-AFTER-588.md): the measurement behind doc/reports/REPORT-M35.md. Outside the build and CI.
#   scripts/m35/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, computes each reply again without Lean and prints the counts. Half a minute, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m35)
python3 -B "$here/cases.py" "$out"
for set in known fresh unit sparse difference; do "$here/.lake/build/bin/m35" "$out/$set.in" 200 > "$out/$set.out"; done
python3 -B "$here/summary.py" "$out" 200
