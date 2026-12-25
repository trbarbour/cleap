#!/usr/bin/env bash
# Step M26 (doc/TASK-LEAN-AFTER-526.md): the search behind doc/reports/REPORT-M26.md. Outside the build and CI.
#   scripts/m26/run.sh DIR [WORK] [--write]
# writes DIR/seek, prints the counts, and compares the outcomes with answers.tsv (`--write` writes that file). WORK is the limit on each request;
# with another one than 100000 there is no comparison with answers.tsv. Run it after `lake build`. The systems come from a fixed seed, so all but the
# times is the same in each run. Then `check.py DIR` checks everything again without Lean, and
# `cases.py --check` compares the table of `Cleap/Bridge/M26Tests.lean`, whose points Lean's kernel checks in the build, with answers.tsv.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
work=100000
if [[ ${1:-} =~ ^[0-9]+$ ]]; then work=$1; shift; fi
cd "$(dirname "$0")"
lake build m26
pids=()
for k in 0 1 2 3; do .lake/build/bin/m26 ../m17/outcomes.tsv "$work" "$k" 4 > "$out/seek.$k" & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
cat "$out"/seek.[0-3] > "$out/seek"
python3 summary.py "$out" "$work" "$@"
