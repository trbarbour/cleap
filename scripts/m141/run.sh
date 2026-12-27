#!/usr/bin/env bash
# Step M141 (doc/TASK-LEAN-AFTER-1033.md): the runs behind doc/reports/REPORT-M141.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m141/run.sh DIR CORPUS
# CORPUS is the file corpus.tsv that `scripts/m121/run.sh` makes in five minutes. Use a machine that does nothing else. It takes about ten minutes.
set -euo pipefail
corpus=$(realpath "$2")
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../m121"
(cd "$(dirname "$corpus")" && sha256sum "$(basename "$corpus")") | cut -d' ' -f1 | diff - <(cut -d' ' -f1 corpus.sha256)
lake build m121 KicsLean/Cleap.Bridge.M141Pick > /dev/null
for name in batches-10-12-1-reduced batches-28-12-1-reduced batches-56-12-1 batches-84-20-5 batches-91-24-7-reduced exams-5-4-written-reduced exams-7-6-written-reduced; do
  grep -P "^$name\t" "$corpus"
done > "$out/long.tsv"
python3 -B "$here/short.py" "$out/short.tsv"
for mode in short long; do
  M141_MODE=$mode M141_FILE="$out/$mode.tsv" M141_OUT="$out/$mode.txt" lake env lean "${options[@]}" "$here/Runs.lean"
done
python3 -B "$here/summary.py" "$out/long.txt" "$out/short.txt" | tee "$out/summary.md"
# The public commands. A plan that stops at a limit is a result, not a failure of this script.
cd "$here/../.."
lake build Cleap.Bridge.M19Confirm Cleap.Bridge.AddRefRec Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen > /dev/null
for plan in 40 56 "56 400000 1000"; do
  file="$out/plan-${plan// /-}"
  # shellcheck disable=SC2086
  python3 -B "$here/plan.py" $plan > "$file.lean"
  start=$(date +%s%N)
  lake env lean "${options[@]}" "$file.lean" > "$file.txt" 2>&1 || true
  echo "plan $plan: $(( ($(date +%s%N) - start) / 1000000 )) ms, $(grep -m1 -oE 'error.*|there is no result at this input' "$file.txt")"
done
