#!/usr/bin/env bash
# Step M88 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M88.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m88/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# All but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m88)
python3 -B "$here/cases.py" "$out"
for set in known fresh wide m45 thousands doubled doubled1000; do
  file=$set limit=100
  if [ "$set" = doubled1000 ]; then file=doubled limit=1000; fi
  "$here/.lake/build/bin/m88" "$out/$file.in" "$limit" copied > "$out/$set.1"
  "$here/.lake/build/bin/m88" "$out/$file.in" "$limit" shared > "$out/$set.2"
  "$here/.lake/build/bin/m88" "$out/$file.in" "$limit" copied > "$out/$set.3"
done
python3 -B "$here/summary.py" "$out"
