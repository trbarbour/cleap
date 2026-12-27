#!/usr/bin/env bash
# Step M113 (doc/TASK-LEAN-AFTER-928.md): the measurement behind doc/reports/REPORT-M113.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m113/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`. It needs valgrind.
# The systems come from fixed seeds and no clock is used, so the replies are the same in each run and the instructions nearly so.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m113)
export m113=$here/.lake/build/bin/m113 out
python3 -B "$here/cases.py" "$out"
for set in plain equal medium long longer stretched wide; do
  for way in free/256 each/129 each/513 {each,mixed,alone,tables,half}/{64,256,1024}; do echo "$set ${way/\// }"; done
done | xargs -P4 -L1 bash -c '"$m113" "$out/$0.in" "$1" "$2" > "$out/$0.$1.$2"'
for set in plain equal medium long longer stretched wide; do
  for way in {mixed,half}/{64,256,1024}; do echo "$set ${way/\// }"; done
done | xargs -P4 -L1 bash -c '"$m113" "$out/$0.in" "$1" "$2" looks > "$out/$0.$1.$2.looks"'
one() { valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$m113" "$out/$1-first.in" "$2" "$3" 2>&1 > /dev/null | awk -v set="$1" -v way="$2" -v bits="$3" '/I *refs/ { gsub(",", "", $NF); print set, way, bits, $NF }'; }
export -f one
{ for set in plain equal medium long longer stretched wide; do
    for way in read free each mixed alone tables half; do echo "$set $way 256"; done
  done
  for set in medium long longer stretched; do for way in each mixed; do echo "$set $way 1024"; done; echo "$set each 513"; done
} | xargs -P4 -L1 bash -c 'one $0 $1 $2' | sort > "$out/instructions"
python3 -B "$here/summary.py" "$out"
