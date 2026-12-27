#!/usr/bin/env bash
# Step M109 (doc/TASK-LEAN-AFTER-928.md): the measurement behind doc/reports/REPORT-M109.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m109/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m109)
python3 -B "$here/cases.py" "$out"
for set in known fresh wide m45 thousands mixed; do "$here/.lake/build/bin/m109" "$out/$set.in" 100 5 > "$out/$set.out"; done
python3 -B "$here/parents.py" "$out"
