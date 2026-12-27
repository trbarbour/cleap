#!/usr/bin/env bash
# Step M145: the measurement behind doc/reports/REPORT-M145.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m145/run.sh DIR [SEED]
# needs `lake build` first and an idle machine. The finder alone runs on all cores, everything after it one after another. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
if [ ! -d "$out/commands" ]; then
  python3 -B ../m135/asked.py "$out/old" 1350 300
  python3 -B ../m135/asked.py "$out/seed" "${2:-1451}" 300
  python3 -B ../m135/asked.py "$out" 1351 24
  python3 -B ask.py held "$out"
  cat "$out"/old/{twos,strip,purse,crowd,circle,thick,digits}.in > "$out/old.in"
  for set in old fresh; do
    split -n "r/$(nproc)" "$out/$set.in" "$out/$set.part."
    for part in "$out/$set".part.*; do echo "$part"; done | xargs -P"$(nproc)" -I{} sh -c '.lake/build/bin/m145 "$1" > "$1.staged"' sh {}
    cat "$out/$set".part.*.staged > "$out/$set.staged"
  done
  python3 -B ask.py commands "$out"
fi
python3 -B lean.py "$out/commands" "$out/memory"
python3 -B summary.py pack "$out" > "$out/recorded.txt"
