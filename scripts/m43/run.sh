#!/usr/bin/env bash
# Step M43 (doc/TASK-LEAN-AFTER-625.md): the measurement behind doc/reports/REPORT-M43.md. Outside the build and CI.
#   scripts/m43/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, computes each reply again without Lean and prints the counts. About a minute, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m43)
python3 -B "$here/measure.py" cases "$out"
sets=(known fresh unit sparse difference large)
for set in "${sets[@]}"; do "$here/.lake/build/bin/m43" "$out/$set.in" 200 400 > "$out/$set.out"; done
for set in "${sets[@]}"; do python3 -B "$here/measure.py" check "$out" "$set" 200 400 > "$out/$set.txt" & done
for job in $(jobs -p); do wait "$job"; done
for set in "${sets[@]}"; do cat "$out/$set.txt"; done
