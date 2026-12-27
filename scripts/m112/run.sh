#!/usr/bin/env bash
# Step M112 (doc/TASK-LEAN-AFTER-928.md): the measurement behind doc/reports/REPORT-M112.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m112/run.sh DIR
# It takes about five minutes.
# writes the requests DIR/*.in and the runs, and prints the counts. Run it after `lake build`, on a machine that does nothing else. All but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
python3 -B "$here/cases.py" "$out"
cd "$here"
lake build Asked m112
for run in 1:forward 2:backward 3:forward; do
  for set in known fresh wide m45 thousands doubled; do
    lake env .lake/build/bin/m112 cases "$out/$set.in" 100 "${run#*:}" > "$out/$set.${run%:*}"
  done
  lake env .lake/build/bin/m112 long 24,48,100,200,400,700 "${run#*:}" > "$out/long.${run%:*}"
done
python3 -B "$here/summary.py" "$out"
