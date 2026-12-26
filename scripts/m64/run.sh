#!/usr/bin/env bash
# Step M64 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M64.md. Outside the build and CI.
#   scripts/m64/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, computes each reply again without Lean and prints the counts. A few minutes, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m64)
python3 -B "$here/measure.py" cases "$out"
for set in known fresh wide; do "$here/.lake/build/bin/m64" "$out/$set.in" 200 4 > "$out/$set.out"; done
"$here/.lake/build/bin/m64" "$out/more.in" 200 2 > "$out/more.out"
python3 -B "$here/measure.py" check "$out" 200
