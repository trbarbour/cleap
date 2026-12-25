#!/usr/bin/env bash
# Step M28 (doc/TASK-LEAN-AFTER-554.md): the measurement behind doc/reports/REPORT-M28.md. Outside the build and CI.
#   scripts/m28/run.sh DIR    writes DIR/sets.out and DIR/near.out, compares the sets with sets.tsv and prints the counts. Under a minute, after `lake build`.
# `M28_OUT=DIR lake env lean -j1 Replay.lean` in this directory then has Lean's kernel check every set, in about 7 minutes, and
# `python3 summary.py DIR` adds its times. `--freeze` writes sets.tsv.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
rm -f "$out/replay.out"
cd "$here"
lake build
M28_OUT="$out" lake env lean Reuse.lean
python3 summary.py "$out"
