#!/usr/bin/env bash
# Step M86 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M86.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m86/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about two minutes. It writes DIR/times.tsv. A line `over` passed 60 s for its eleven runs.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")"
lake build
one() {
  printf 'import Point\nset_option maxRecDepth 100000\nm86 "%s" "%s" %s 11\n' "$1" "$2" "$3" > "$out/One.lean"
  timeout 60 lake env lean -DmaxHeartbeats=0 "$out/One.lean" > "$out/one.txt" 2>&1 || true
  grep -P '^M86\t' "$out/one.txt" || printf 'M86\t%s\t%s\t%s\tover\n' "$1" "$2" "$3"
}
for d in 10 100 1000 10000 100000 1000000 10000000; do
  for shape in chain scale; do for way in plain within stopped; do one "$way" "$shape" "$d"; done; done
  one bits chain "$d"
done > "$out/times.tsv"
for d in 10 100 1000 10000 20000 30000; do one log2 chain "$d"; done >> "$out/times.tsv"
rm "$out/One.lean" "$out/one.txt"
cat "$out/times.tsv"
