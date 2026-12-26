#!/usr/bin/env bash
# Step M53 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M53.md. Outside the build and CI.
#   scripts/m53/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, computes each reply again without Lean and prints the counts. About a minute, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m53)
python3 -B "$here/measure.py" cases "$out"
for set in known fresh wide; do "$here/.lake/build/bin/m53" "$out/$set.in" 200 4 > "$out/$set.out"; done
python3 -B "$here/measure.py" check "$out" 200 4
