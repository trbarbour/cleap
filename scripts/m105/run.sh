#!/usr/bin/env bash
# Step M105 (doc/TASK-LEAN-AFTER-867.md): the measurement behind doc/reports/REPORT-M105.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m105/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m105)
python3 -B "$here/cases.py" "$out"
for kind in grow edit; do
  for set in known fresh unit sparse difference; do "$here/.lake/build/bin/m105" "$out/$set.$kind" 200 5 > "$out/$set.$kind.out"; done
done
python3 -B "$here/carried.py" "$out"
