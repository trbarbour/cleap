#!/usr/bin/env bash
# Step M101 (doc/TASK-LEAN-AFTER-867.md): the measurement behind doc/reports/REPORT-M101.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m101/run.sh DIR
# writes the requests DIR/*.in and the runs, and prints the counts. Run it after `lake build`, on a machine that does nothing else. All but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
python3 -B "$here/cases.py" "$out"
cd "$here"
lake build Asked m101
for set in known fresh wide m45 thousands doubled doubled1000; do
  file=$set limit=100
  if [ "$set" = doubled1000 ]; then file=doubled limit=1000; fi
  lake env .lake/build/bin/m101 "$out/$file.in" "$limit" forward > "$out/$set.1"
  lake env .lake/build/bin/m101 "$out/$file.in" "$limit" backward > "$out/$set.2"
  lake env .lake/build/bin/m101 "$out/$file.in" "$limit" forward > "$out/$set.3"
done
python3 -B "$here/summary.py" "$out"
