#!/usr/bin/env bash
# Step M79 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M79.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m79/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m79)
for step in m30 m34 m40 m62; do python3 -B "$here/../$step/cases.py" "$out"; done
python3 -B "$here/cases.py" "$out"
m79=$here/.lake/build/bin/m79
"$m79" ways > "$out/ways"
for set in known permuted neighbours fresh wide new small coupled wider far train30 train100 train300 train1000 train3000 middle steep equation \
  close between remote more large equal edge; do
  "$m79" look "$out/$set.in" 20 200 2000 > "$out/$set.look"
  "$m79" replay "$out/$set.in" > "$out/$set.replay"
  "$m79" time "$out/$set.in" 5 > "$out/$set.time"
done
python3 -B "$here/summary.py" "$out" | tee "$out/summary.txt" # recorded.txt is the one behind the report
