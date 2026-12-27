#!/usr/bin/env bash
# Step M102 (doc/TASK-LEAN-AFTER-867.md): the measurement behind doc/reports/REPORT-M102.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m102/run.sh DIR BEFORE AFTER
# BEFORE and AFTER are checkouts with this directory in them, AFTER with once.patch applied. Run `lake build` in both first. Then nothing else may run, for about two hours.
# The question about the kernel alone needs one checkout and two minutes: lake lean scripts/m102/Reuse.lean
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
before=$(cd "$2" && pwd)
after=$(cd "$3" && pwd)
python3 -B "$here/../m33/cases.py" "$out"
for tree in "$before" "$after"; do (cd "$tree/scripts/m33" && lake build M33 m33) && (cd "$tree/scripts/m102" && lake build); done
for part in client generated; do python3 -B "$here/compare.py" "$out" "$before" "$after" "$part"; done
python3 -B "$here/summary.py" "$out" slow | tr '\n' '\0' | xargs -0 python3 -B "$here/compare.py" "$out" "$before" "$after" again
python3 -B "$here/summary.py" "$out"
