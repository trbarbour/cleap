#!/usr/bin/env bash
# Step M21 (doc/TASK-LEAN-PARALLEL-478.md): the measurement behind doc/reports/REPORT-M21.md. Outside the build and CI.
#   scripts/m21/run.sh DIR [--write]    writes DIR/seek and DIR/control, prints the counts and compares the outcomes with points.tsv
# Run it after `lake build`. It takes a few seconds on 4 cores. The systems come from fixed seeds, so all but the times is the same in each run.
# Then: `check.py DIR DIR15 [--z3]` checks everything again without Lean, on the systems that `scripts/m15/run.sh DIR15` wrote;
# `replay.sh DIR` proves each result in Lean's kernel and times it; `cases.py DIR` prints the tables of `Cleap/Bridge/M21Tests.lean`.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
cd "$(dirname "$0")"
lake build m21
for mode in seek control; do
  pids=()
  for k in 0 1 2 3; do .lake/build/bin/m21 "$mode" ../m15/residual.tsv "$k" 4 > "$out/$mode.$k" & pids+=($!); done
  for p in "${pids[@]}"; do wait "$p"; done
  cat "$out/$mode".[0-3] > "$out/$mode"
done
python3 summary.py "$out" "$@"
