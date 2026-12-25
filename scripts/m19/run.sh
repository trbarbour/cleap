#!/usr/bin/env bash
# Step M19 (doc/TASK-LEAN-AFTER-476.md): the measurement behind doc/reports/REPORT-M19.md. Outside the build and CI.
#   scripts/m19/run.sh DIR [REPEATS]    writes DIR/N.tsv for each repeat (3) and prints the medians
# Run it after `lake build`, on a machine that does nothing else: about three minutes for each repeat, one of them for A:1813. One process at a time.
# `M19_CASES=both,pinned` measures those cases only. A certificate that doesn't check, a search with another reply, or an axiom other
# than `propext` and `Quot.sound` stops it.
set -euo pipefail
out=$1
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
for i in $(seq "${2:-3}"); do (cd "$here/../.." && lake env lean -j1 scripts/m19/Measure.lean) > "$out/$i.tsv"; done
python3 -I "$here/summary.py" "$out"/*.tsv
