#!/usr/bin/env bash
# Step M37 (doc/TASK-LEAN-AFTER-588.md): the measurement behind doc/reports/REPORT-M37.md. Outside the build and CI.
#   scripts/m37/run.sh DIR    writes DIR/kernel.out and prints the tables. Under a minute, after `lake build`.
# All but the times is the same in each run. It stops with an error where the kernel accepts a wrong claim.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
cd "$here/../.."
M37_OUT="$out" lake -q lean scripts/m37/Kernel.lean -- -j1
python3 "$here/summary.py" "$out"
