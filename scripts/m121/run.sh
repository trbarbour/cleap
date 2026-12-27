#!/usr/bin/env bash
# Step M121 (doc/TASK-LEAN-AFTER-976.md): the runs behind doc/reports/REPORT-M121.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m121/run.sh DIR [--times]
# collects the corpus in DIR, checks it without Lean, prints the lengths and has the kernel check the derivations of the applications. It takes about five minutes after `lake build`.
# With `--times` the last part runs alone and one derivation after another. Without it three processes share the work, and their times mean little.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
# Runs in parallel: each is waited for by its id, so that every exit code counts.
jobs=()
collect() { local job; for job in "${jobs[@]}"; do wait "$job"; done; jobs=(); }
cd "$here"
lake build m121 > /dev/null
python3 -B apps.py "$out"
PYTHONPATH=../m30 python3 -B -c 'import sys, cases; sys.stdout.writelines(r.line() for r in cases.known())' > "$out/known.in"
../m88/run.sh "$out/m88" > "$out/m88.log" &
jobs+=($!)
lake env lean "${options[@]}" Scan.lean > "$out/scan.tsv" &
jobs+=($!)
.lake/build/bin/m121 "$out/apps.in" 8 1000 60 1000 > "$out/usual.tsv" &
jobs+=($!)
.lake/build/bin/m121 "$out/apps.in" 50 100000 2000 100000 > "$out/wide.tsv" &
jobs+=($!)
collect
python3 -B lengths.py "$out"
(cd "$out" && sha256sum corpus.tsv) | diff - corpus.sha256
echo "The derivations of the applications are the recorded ones. Name, lines, characters of the source, then microseconds to read the source, to make the term, for the kernel and compiled:"
if [ "${2:-}" = --times ]; then
  for i in 0 1 2; do M121_CORPUS="$out/corpus.$i" lake env lean "${options[@]}" Replay.lean; done
else
  for i in 0 1 2; do M121_CORPUS="$out/corpus.$i" lake env lean "${options[@]}" Replay.lean & jobs+=($!); done
  collect
fi
