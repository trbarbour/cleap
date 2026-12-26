#!/usr/bin/env bash
# Step M62 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M62.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m62/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m62)
python3 -B "$here/cases.py" "$out"
m62=$here/.lake/build/bin/m62
"$m62" ways > "$out/ways"
for set in train30 train100 train300 train1000 train3000 middle base rows whole steep sparse equation; do
  "$m62" replay "$out/$set.in" > "$out/$set.replay"
  "$m62" time "$out/$set.in" 5 > "$out/$set.time"
done
python3 -B "$here/summary.py" "$out" | tee "$out/summary.txt" # recorded.txt is the one behind the report
