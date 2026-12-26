#!/usr/bin/env bash
# Step M70 (doc/TASK-LEAN-AFTER-726.md): the measurement behind doc/reports/REPORT-M70.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m70/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m70)
python3 -B "$here/cases.py" "$out"
ways=(finder chain plain 2 5 10 100 2+chain 5+chain 10+chain 100+chain 2+finder 5+finder 10+finder 100+finder)
back=()
for w in "${ways[@]}"; do back=("$w" "${back[@]}"); done
for set in known fresh wide m45 thousands; do
  "$here/.lake/build/bin/m70" "$out/$set.in" "${ways[@]}" > "$out/$set.1"
  "$here/.lake/build/bin/m70" "$out/$set.in" "${back[@]}" > "$out/$set.2"
  "$here/.lake/build/bin/m70" "$out/$set.in" "${ways[@]}" > "$out/$set.3"
done
python3 -B "$here/summary.py" "$out"
