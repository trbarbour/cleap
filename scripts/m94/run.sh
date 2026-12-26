#!/usr/bin/env bash
# Step M94 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M94.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m94/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m94)
python3 -B "$here/cases.py" "$out"
for kind in grow retry; do
  for set in known fresh unit sparse difference; do
    for limit in 200 6; do "$here/.lake/build/bin/m94" "$out/$set.$kind" "$limit" 5 > "$out/$set.$kind.$limit"; done
  done
done
python3 -B "$here/summary.py" "$out"
