#!/usr/bin/env bash
# Step M98 (doc/TASK-LEAN-AFTER-867.md): the measurement behind doc/reports/REPORT-M98.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m98/run.sh DIR
# writes the requests DIR/*.in and the runs, and prints the counts. Run it after `lake build`, on a machine that does nothing else. All but the times is the same in each run.
# It takes about 15 minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
python3 -B "$here/cases.py" "$out"
cd "$here"
lake build Asked m98
for set in known fresh wide m45 thousands boxes; do
  searches=100; if [ "$set" = boxes ]; then searches=18; fi
  lake env .lake/build/bin/m98 "$out/$set.in" "$searches" forward > "$out/$set.1"
  lake env .lake/build/bin/m98 "$out/$set.in" "$searches" backward > "$out/$set.2"
  lake env .lake/build/bin/m98 "$out/$set.in" "$searches" forward > "$out/$set.3"
done
python3 -B "$here/summary.py" "$out"
