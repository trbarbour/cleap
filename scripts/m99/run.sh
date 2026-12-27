#!/usr/bin/env bash
# Step M99 (doc/TASK-LEAN-AFTER-867.md): the measurement behind doc/reports/REPORT-M99.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m99/run.sh DIR
# writes the streams DIR/*.strong and DIR/*.mixed and the runs, and prints the counts. Run it after `lake build`, on a machine that does nothing else. All but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
python3 -B "$here/cases.py" "$out"
cd "$here"
lake build Asked m99
for set in known fresh wide m45 thousands; do
  for kind in strong mixed; do
    lake env .lake/build/bin/m99 "$out/$set.$kind" 200 forward > "$out/$set.$kind.1"
    lake env .lake/build/bin/m99 "$out/$set.$kind" 200 backward > "$out/$set.$kind.2"
    lake env .lake/build/bin/m99 "$out/$set.$kind" 200 forward > "$out/$set.$kind.3"
  done
done
python3 -B "$here/summary.py" "$out"
