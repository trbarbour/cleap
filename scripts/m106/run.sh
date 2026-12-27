#!/usr/bin/env bash
# Step M106 (doc/TASK-LEAN-AFTER-928.md): the measurement behind doc/reports/REPORT-M106.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m106/run.sh DIR [SEED]
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m106)
python3 -B "$here/cases.py" "$out" "${2:-1060}"
for k in 1 2 3; do
  ways="old scan row front wait divided both"
  [ $k = 2 ] && ways="both divided wait front row scan old"
  for set in small modest factor large mixed; do
    for allowance in 10 100 1000; do
      for way in $ways; do "$here/.lake/build/bin/m106" "$out/$set.in" "$way" "$allowance" > "$out/$set.$way.$allowance.$k"; done
    done
  done
  for way in $ways; do "$here/.lake/build/bin/m106" "$out/family.in" "$way" 1000 > "$out/family.$way.1000.$k"; done
done
python3 -B "$here/summary.py" "$out"
command -v valgrind > /dev/null || { echo "no valgrind: instructions not counted"; exit 0; }
head -1000 "$out/small.in" > "$out/small-first.in"; head -300 "$out/large.in" > "$out/large-first.in"; : > "$out/empty.in"
one() { valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$here/.lake/build/bin/m106" "$out/$1.in" "$2" 1000 2>&1 > /dev/null | awk -v set="$1" -v way="$2" '/I *refs/ { gsub(",", "", $NF); print set, way, $NF }'; }
export -f one; export here out
{ echo empty old; for set in small-first large-first; do for way in old scan wait divided; do echo "$set $way"; done; done; } | xargs -P4 -L1 bash -c 'one $0 $1' | sort > "$out/instructions"
cat "$out/instructions"
