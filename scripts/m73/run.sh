#!/usr/bin/env bash
# Step M73 (doc/TASK-LEAN-AFTER-726.md): the measurement behind doc/reports/REPORT-M73.md. Outside the build and CI.
#   scripts/m73/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, checks each reply again without Lean and prints the counts. A few minutes, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m73)
python3 -B "$here/measure.py" cases "$out"
for set in mixed even wide missed; do "$here/.lake/build/bin/m73" "$out/$set.in" 256 > "$out/$set.out"; done
python3 -B "$here/measure.py" check "$out"
