#!/usr/bin/env bash
# Step M150 (doc/TASK-LEAN-AFTER-1147.md): the runs behind doc/reports/REPORT-M150.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m150/run.sh DIR CORPUS
# CORPUS is the file corpus.tsv that `scripts/m121/run.sh` makes in five minutes. Use a machine that does nothing else. It takes about ten minutes.
set -euo pipefail
corpus=$(realpath "$2")
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../m121"
(cd "$(dirname "$corpus")" && sha256sum "$(basename "$corpus")") | cut -d' ' -f1 | diff - <(cut -d' ' -f1 corpus.sha256)
lake build m121 KicsLean/Cleap.Bridge.M150Sparse > /dev/null
for name in batches-10-12-1-reduced batches-28-12-1-reduced batches-56-12-1 batches-84-20-5 batches-91-24-7-reduced exams-5-4-written-reduced exams-7-6-written-reduced; do
  grep -P "^$name\t" "$corpus"
done > "$out/long.in"
python3 -B "$here/dense.py" "$out/dense.in"
cat "$out/dense.in" >> "$out/long.in"
python3 -B "$here/../m141/short.py" "$out/short.in"
for mode in short long; do
  M150_MODE=$mode M150_FILE="$out/$mode.in" M150_OUT="$out/$mode.txt" lake env lean "${options[@]}" "$here/Runs.lean"
  python3 -B "$here/../m141/summary.py" --pack "$out/$mode.txt" > "$out/$mode.tsv"
done
: > "$out/memory.tsv"
for name in batches-56-12-1 batches-91-24-7-reduced exams-7-6-written-reduced dense-64-1in1; do
  for _ in 1 2 3; do
    for way in load list packed thin packed-raw thin-raw; do
      kib=$(M150_MODE=$way M150_NAME=$name M150_FILE="$out/long.in" lake env python3 -B "$here/peak.py" lean "${options[@]}" "$here/Runs.lean")
      printf '%s\t%s\t%s\n' "$name" "$way" "$kib" >> "$out/memory.tsv"
    done
  done
done
python3 -B "$here/summary.py" "$out/long.tsv" "$out/short.tsv" "$out/memory.tsv" | tee "$out/summary.md"
