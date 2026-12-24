#!/usr/bin/env bash
# Step M16 (doc/TASK-LEAN-AFTER-451.md): the measurement behind doc/reports/REPORT-M16.md. Outside the build and CI.
#   scripts/m16/run.sh DIR [SET...]    writes DIR/SET.root and prints the counts (sets A B C E, or D)
# Run it after `lake build`; it takes about a minute on four cores. The systems come from fixed seeds, so all but the times is the same in each
# run. `kernel.py DIR` then times a sample in Lean's kernel, `lake env lean Clients.lean` goes through the queries of the repository, and
# `witness.py DIR A B C E` prints the evidence that M16Tests checks. The last, and a part of the counts, need the package z3-solver.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
[ $# -gt 0 ] || set -- A B C E
cd "$(dirname "$0")"
lake build m16
for set in "$@"; do
  pids=()
  for k in 0 1 2 3; do .lake/build/bin/m16 root "$set" "$k" 4 > "$out/$set.$k" & pids+=($!); done
  for p in "${pids[@]}"; do wait "$p"; done
  cat "$out/$set".[0-3] > "$out/$set.root"
  rm "$out/$set".[0-3]
done
python3 summary.py "$out" "$@"
