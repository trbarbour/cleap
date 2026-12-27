#!/usr/bin/env bash
# Step M114 (doc/TASK-LEAN-AFTER-928.md): the measurement behind doc/reports/REPORT-M114.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m114/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m114)
python3 -B "$here/cases.py" "$out"
for set in fresh unit sparse difference later long; do "$here/.lake/build/bin/m114" "$out/$set.in" 200 5 > "$out/$set.out"; done
python3 -B "$here/kept.py" "$out"
