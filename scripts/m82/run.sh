#!/usr/bin/env bash
# Step M82 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M82.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m82/run.sh DIR BEFORE
# BEFORE is a second checkout: this one without the change of `refute?`, with this directory copied into it. Run `lake build` in both first. Then nothing else may run, for about an hour.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
before=$(cd "$2" && pwd)
after=$(cd "$here/../.." && pwd)
python3 -B "$here/../m33/cases.py" "$out"
for tree in "$before" "$after"; do (cd "$tree/scripts/m33" && lake build M33 m33) && (cd "$tree/scripts/m82" && lake build); done
for part in client generated; do python3 -B "$here/compare.py" "$out" "$before" "$after" "$part"; done
python3 -B "$here/summary.py" "$out"
