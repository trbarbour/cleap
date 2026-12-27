#!/usr/bin/env bash
# Step M119 (doc/TASK-LEAN-AFTER-976.md): the measurement behind doc/reports/REPORT-M119.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m119/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m119)
python3 -B "$here/cases.py" "$out"
for facts in 60 15; do
  for set in near near2 coupled small crowded later; do "$here/.lake/build/bin/m119" "$out/$set.in" "$facts" 3 > "$out/$set.$facts"; done
done
python3 -B "$here/retry.py" "$out"
