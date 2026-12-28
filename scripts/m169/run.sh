#!/usr/bin/env bash
# Step M169 (doc/TASK-LEAN-AFTER-1258.md): the measurement behind doc/reports/REPORT-M169.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m169/run.sh DIR    after `lake build`, and `pip install z3-solver`, on a machine that does nothing else. Everything but the times and the memory is the same in each run.
#   scripts/m169/evidence.py scripts/m169/recorded    reads the recorded run again
#   scripts/m169/repeat.py DIR DIR    rule R0 on two runs
#   scripts/m169/why.py DIR    where a new run stops at what it misses, for the kind `edit`
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m169)
python3 -B "$here/cases.py" "$out/streams"
m169="$here/.lake/build/bin/m169"
sets="fresh unit sparse difference mixed later held drawn coarse unseen"
each() { # what to do with each set, kind and limit
  for set in $sets; do
    for part in turns:200 seeds:200 edit:200 adds:200 grow:200 rise:200 recast:200 turns:20 seeds:20; do "$1" "$set" "${part%:*}" "${part#*:}" | sed "s/^/$set\t${part%:*}\t${part#*:}\t/"; done
  done
}
follow() { "$m169" trace "$out/streams/$1.$2" "$3"; }
clock() { "$m169" "$out/streams/$1.$2" "$3" 5; }
hold() { "$m169" hold "$out/streams/$1.$2" "$3" "$4" "$5" "$6" | sed "s/^/$1\t$2\t/"; }
[ -e "$out/truth.tsv.xz" ] || python3 -B "$here/truth.py" "$out"
each follow | python3 -B "$here/pack.py" | xz -9e > "$out/trace.tsv.xz"
each clock | xz -9 > "$out/times.tsv.xz"
for set in $sets; do
  for asked in 0 1; do
    for way in nothing names how both regain shared late kept rebuilt once early spare; do hold "$set" turns "$way" "$asked" 100 0; done
    for way in nothing shared late kept rebuilt early spare; do
      for edits in 8 16; do hold "$set" edit "$way" "$asked" 40 "$edits"; done
    done
  done
done > "$out/held.tsv"
python3 -B "$here/evidence.py" "$out"
