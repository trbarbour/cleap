#!/usr/bin/env bash
# Step M42 (doc/TASK-LEAN-AFTER-625.md): the measurement behind doc/reports/REPORT-M42.md. Outside the build and CI.
#   scripts/m42/run.sh DIR
# writes step M35's requests DIR/*.in and the runs DIR/*.out, computes each reply again without Lean and prints the counts, after `lake build`.
# The systems come from step M35's fixed seeds, so the result is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m42)
python3 -B "$here/../m35/cases.py" "$out"
for set in known fresh unit sparse difference; do "$here/.lake/build/bin/m42" "$out/$set.in" 200 > "$out/$set.out"; done
python3 -B "$here/summary.py" "$out" 200
