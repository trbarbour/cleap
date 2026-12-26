#!/usr/bin/env bash
# Step M54 (doc/TASK-LEAN-AFTER-654.md): the replay behind doc/reports/REPORT-M54.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m54/run.sh DIR    after `lake build`. A few minutes. The output is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m54)
python3 -B "$here/replay.py" propose "$out" 200
for set in unbounded box fresh unit sparse; do "$here/.lake/build/bin/m54" runs "$out/$set.in" 200 > "$out/$set.out"; done
"$here/.lake/build/bin/m54" checks "$out/checks.in" > "$out/checks.out"
python3 -B "$here/replay.py" compare "$out" 200
