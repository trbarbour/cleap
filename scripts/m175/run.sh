#!/usr/bin/env bash
# Step M175: the measurement behind doc/reports/REPORT-M175.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m175/run.sh DIR
# needs `lake build` first and an idle machine. Each set is run three times on all cores, about a minute for a run. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
bin=$here/.lake/build/bin
if [ ! -e "$out/made" ]; then
  python3 -B ../m155/mixed.py 1752 1500 > "$out/fresh.in"
  python3 -B needed.py 1752 1000 > "$out/needed.in"
  python3 -B ../m135/asked.py "$out/a" 1350 300
  python3 -B ../m135/asked.py "$out/b" 1451 300
  { cat "$out"/a/{twos,strip,purse,crowd,circle,thick,digits}.in; cat "$out"/b/{purse,crowd,circle,thick,digits}.in | sed 's/:/:n/'; } > "$out/old.in"
  touch "$out/made"
fi
cd "$out"
for set in fresh needed old; do
  [ -e $set.reach ] || { $bin/reach $set.in > $set.tmp; mv $set.tmp $set.reach; }
  for k in 1 2 3; do
    [ -e $set.$k.out ] && continue
    split -n "r/$(nproc)" $set.in $set.part.
    for part in $set.part.??; do echo $part; done | xargs -P"$(nproc)" -I{} sh -c "$bin/orders \"\$1\" > \"\$1.got\"" sh {}
    cat $set.part.??.got > $set.tmp
    rm $set.part.*
    mv $set.tmp $set.$k.out
  done
done
python3 -B "$here/summary.py" pack . runs.tsv.xz
python3 -B "$here/summary.py" fresh.in needed.in old.in > summary.txt
