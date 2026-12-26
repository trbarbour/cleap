#!/usr/bin/env bash
# Step M55 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M55.md. Outside the build and CI.
#   scripts/m55/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, checks each reply again without Lean and prints the counts. Under a minute, after `lake build`.
# The systems come from fixed seeds, so the result is the same in each run, but for the times. The sets run one after another, on an otherwise idle machine.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m55)
python3 -B "$here/../m45/measure.py" cases "$out"
for set in known fresh even wide; do "$here/.lake/build/bin/m55" "$out/$set.in" 256 > "$out/$set.out"; done
python3 -B "$here/measure.py" "$out" 256
