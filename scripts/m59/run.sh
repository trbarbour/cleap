#!/usr/bin/env bash
# Step M59 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M59.md. Outside the build and CI.
#   scripts/m59/run.sh DIR
# writes the requests DIR/*.in and the runs DIR/*.out, does each search again without Lean and prints the counts. Under a minute, after `lake build`.
# The systems come from fixed seeds. Only the times differ from run to run, and they need a quiet machine.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m59)
python3 -B "$here/../m43/measure.py" cases "$out"
sets=(known fresh unit sparse difference large)
for set in "${sets[@]}"; do "$here/.lake/build/bin/m59" "$out/$set.in" 200 400 > "$out/$set.out"; done
"$here/.lake/build/bin/m59" "$out/large.in" 200 20000 > "$out/more.out"
for set in "${sets[@]}"; do python3 -B "$here/measure.py" "$out" "$set" "$set" 200 400; done
python3 -B "$here/measure.py" "$out" more large 200 20000
