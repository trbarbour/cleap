#!/usr/bin/env bash
# Step M160 (doc/TASK-LEAN-AFTER-1201.md): the measurement behind doc/reports/REPORT-M160.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m160/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times and the memory is the same in each run.
#   scripts/m160/evidence.py scripts/m160/recorded    reads the recorded run again
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m160)
python3 -B "$here/cases.py" "$out/streams"
m160="$here/.lake/build/bin/m160"
sets="fresh unit sparse difference mixed later held drawn coarse"
each() { # what to do with each set, kind and limit
  for set in $sets; do
    for part in turns:200 seeds:200 edit:200 adds:200 grow:200 rise:200 recast:200 turns:20 seeds:20; do "$1" "$set" "${part%:*}" "${part#*:}" | sed "s/^/$set\t${part%:*}\t${part#*:}\t/"; done
  done
}
follow() { "$m160" trace "$out/streams/$1.$2" "$3"; }
clock() { "$m160" "$out/streams/$1.$2" "$3" 5; }
hold() { "$m160" hold "$out/streams/$1.$2" "$3" "$4" "$5" "$6" | sed "s/^/$1\t$2\t/"; }
each follow | xz -6 > "$out/trace.tsv.xz"
each clock | xz -9 > "$out/times.tsv.xz"
for set in $sets; do
  for asked in 0 1; do
    for way in nothing names how both regain shared late kept rebuilt; do hold "$set" turns "$way" "$asked" 100 0; done
    for way in nothing shared late kept rebuilt; do
      for edits in 8 16; do hold "$set" edit "$way" "$asked" 40 "$edits"; done
    done
  done
done > "$out/held.tsv"
python3 -B "$here/evidence.py" "$out"
