#!/usr/bin/env bash
# Step M25 (doc/TASK-LEAN-PARALLEL-501.md): the measurement behind doc/reports/REPORT-M25.md. Outside the build and CI.
#   scripts/m25/run.sh FILE     writes the table to FILE. Less than a minute.
# The systems come from fixed seeds, so all but the times is the same in each run. `propose.py` writes the certificates; here they are
# compared with it and then checked by Lean.
set -euo pipefail
out=$(realpath "$1")
cd "$(dirname "$0")/../.."
python3 scripts/m25/propose.py --check
lake build Cleap.Bridge.M25Box Cleap.Bridge.M25Client > /dev/null
lake env lean -j1 scripts/m25/Replay.lean > "$out" || { cat "$out"; exit 1; }
cat "$out"
