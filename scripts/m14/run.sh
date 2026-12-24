#!/usr/bin/env bash
# Step M14 (doc/TASK-LEAN-AFTER-451.md): the measurement behind doc/reports/REPORT-M14.md. Outside the build and CI.
#   scripts/m14/run.sh DIR    writes DIR/SET.{find,table} for the sets A B C E and prints the counts
# Run it after `lake build`. The systems come from fixed seeds, so all but the times is the same in each run. Every process has a limit on
# its address space of 6 GB, of which Lean's runtime reserves about 3 without using them; `peak.py` reports what was in use.
# `python3 scripts/m14/kernel.py DIR` then times a sample in Lean's kernel.
set -euo pipefail
out=$1
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
(cd "$here" && lake build m14)
m14() { python3 "$here/peak.py" 6000 900 "$here/.lake/build/bin/m14" "$@"; }
for set in A B C E; do m14 find $set > "$out/$set.find" & done; wait
for set in A B C; do m14 table $set > "$out/$set.table" & done; wait
for i in 0 1 2 3; do m14 table E $((i * 2500)) $((i * 2500 + 2500)) > "$out/E.table.$i" & done; wait
cat "$out"/E.table.[0-3] > "$out/E.table"
python3 "$here/summary.py" "$out"
