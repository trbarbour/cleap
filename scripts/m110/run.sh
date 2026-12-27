#!/usr/bin/env bash
# Step M110 (doc/TASK-LEAN-AFTER-928.md): the counts behind doc/reports/REPORT-M110.md. Outside the build and CI. PROTOCOL.md says what is counted.
#   scripts/m110/run.sh DIR
# writes the requests DIR/*.in and the steps DIR/*.out, checks them and prints the counts. Run it after `lake build`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m110)
python3 -B "$here/cases.py" "$out" 1100
for set in short long wide; do "$here/.lake/build/bin/m110" "$out/$set.in" > "$out/$set.out"; done
python3 -B "$here/summary.py" "$out"
