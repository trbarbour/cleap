#!/usr/bin/env bash
# Step M60 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M60.md. Outside the build and CI.
#   scripts/m60/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, computes each reply again without Lean and prints the counts. About a minute, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m60)
python3 -B "$here/../m44/measure.py" cases "$out"
for set in known fresh wide; do "$here/.lake/build/bin/m60" "$out/$set.in" 200 > "$out/$set.out"; done
python3 -B "$here/measure.py" "$out"
