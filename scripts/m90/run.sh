#!/usr/bin/env bash
# Step M90 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M90.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m90/run.sh DIR    after `lake build`. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m90)
python3 -B "$here/check.py" cases "$out"
m90=$here/.lake/build/bin/m90
for set in base steep sparse equation held; do
  "$m90" replies "$out/$set.in" > "$out/$set.replies"
  "$m90" visits "$out/$set.in" > "$out/$set.visits"
done
# The times: nothing else runs now.
for set in base steep sparse equation held; do "$m90" times "$out/$set.in" 5 > "$out/$set.times"; done
python3 -B "$here/check.py" show "$out"
