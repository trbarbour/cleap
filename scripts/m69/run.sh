#!/usr/bin/env bash
# Step M69 (doc/TASK-LEAN-AFTER-726.md): the measurement behind doc/reports/REPORT-M69.md. Outside the build and CI.
#   scripts/m69/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, checks each reply again without Lean and prints the counts. About five minutes, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m69)
python3 -B "$here/measure.py" cases "$out"
for set in known fresh wide modulus; do "$here/.lake/build/bin/m69" "$out/$set.in" 200 256 8 > "$out/$set.out" & done
for job in $(jobs -p); do wait "$job"; done
python3 -B "$here/measure.py" check "$out"
