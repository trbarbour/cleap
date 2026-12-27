#!/usr/bin/env bash
# Step M128A: `#logic_neg_confirm` before and after its message for a stopped check. Outside the build and CI. PROTOCOL.md says what is claimed.
#   [ONLY=chain] scripts/m128a/run.sh BEFORE DIR
# BEFORE is a checkout of main 30d74324. Runs the same requests there and here, in turns, writes the lines to DIR and prints the comparison. It exits with 1 if a claim fails. Use a machine that does nothing else. It takes about ten minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd)
before=$(cd "$1" && pwd)
out=$(mkdir -p "$2" && cd "$2" && pwd)
for tree in "$before" "$here"; do (cd "$tree" && lake build Cleap.Bridge.M116Tests > /dev/null); done
# From DIR, so that the file has the same module name in both, and so the constants have the same names.
cp "$here/scripts/m128a/Runs.lean" "$out/Runs.lean"
turn() { (cd "$1" && lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false "$out/Runs.lean" > "$out/$2"); }
turn "$before" before-1
turn "$here" after-1
turn "$here" after-2
turn "$before" before-2
python3 -B "$here/scripts/m128a/compare.py" "$out"
