#!/usr/bin/env bash
# Step M46 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M46.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m46/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times and the memory is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m46)
python3 -B "$here/cases.py" "$out"
m46=$here/.lake/build/bin/m46
for set in m33 m45 parts thousands scaled; do
  for k in 1 2 3; do
    ways="old 0 100 1000 10000"
    [ $k = 2 ] && ways="10000 1000 100 0 old"
    for way in $ways; do "$m46" "$out/$set.in" "$way" > "$out/$set.$way.$k"; done
  done
  "$m46" "$out/$set.in" 1000000000 > "$out/$set.need"
  "$m46" "$out/$set.in" sizes 10000 > "$out/$set.sizes"
done
python3 -B "$here/summary.py" "$out"
