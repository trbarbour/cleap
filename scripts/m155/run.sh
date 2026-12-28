#!/usr/bin/env bash
# Step M155: the measurement behind doc/reports/REPORT-M155.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m155/run.sh DIR
# needs `lake build` first and an idle machine. The searches alone run on all cores, the commands after them one after another. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
bin=.lake/build/bin
if [ ! -e "$out/prepared" ]; then
  python3 -B mixed.py 1551 1500 > "$out/fresh.in"
  python3 -B ../m135/asked.py "$out/a" 1350 300
  python3 -B ../m135/asked.py "$out/b" 1451 300
  python3 -B ../m135/asked.py "$out/sample" 1351 24
  { cat "$out"/a/{twos,strip,purse,crowd,circle,thick,digits}.in; cat "$out"/b/{purse,crowd,circle,thick,digits}.in | sed 's/:/:n/'; } > "$out/old.in"
  for set in fresh old; do
    split -n "r/$(nproc)" "$out/$set.in" "$out/$set.part."
    for part in "$out/$set".part.??; do echo "$part"; done | xargs -P"$(nproc)" -I{} sh -c "$bin/finder \"\$1\" > \"\$1.finder\"" sh {}
    cat "$out/$set".part.??.finder > "$out/$set.finder"
  done
  python3 -B ask.py "$out"
  { python3 -B summary.py outside "$out"; grep '^digits:17	' "$out/sample/digits.in"; sed -n 's/^lost //p' "$out/held.in"; } > "$out/traced.in"
  $bin/rounds "$out/traced.in" > "$out/rounds.txt"
  touch "$out/prepared"
fi
python3 -B lean.py "$out/commands"
python3 -B ask.py "$out" rest
for k in $(seq 4); do echo "$k"; done | xargs -P4 -I{} python3 -B lean.py "$out/rest" {}
sed -n 's/^lost //p' "$out/held.in" | split -l1 - "$out/lost.part."
for part in "$out"/lost.part.??; do echo "$part"; done | xargs -P"$(nproc)" -I{} sh -c "$bin/shrink \"\$1\" > \"\$1.small\"" sh {}
cat "$out"/lost.part.??.small > "$out/small.in"
python3 -B summary.py pack "$out" > "$out/recorded.txt"
