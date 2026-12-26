#!/usr/bin/env bash
# Step M50 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M50.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m50/run.sh DIR
# Run it after `lake build`, on a machine with 15 GB that does nothing else: about half an hour. It stops at an axiom other than `propext` and `Quot.sound`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
"$here/../m40/run.sh" "$out/m40"
cp "$out/m40/points.tsv" "$out/points.tsv"
cd "$here"
lake build
export LEAN_PATH=$(lake env printenv LEAN_PATH)
for part in sizes wider points; do python3 -B measure.py "$out" "$part"; done
python3 -B summary.py "$out"
