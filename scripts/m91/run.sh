#!/usr/bin/env bash
# Step M91 (doc/TASK-LEAN-AFTER-811.md): the measurement behind doc/reports/REPORT-M91.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m91/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about ten minutes. It writes DIR/times.tsv and DIR/readers.txt.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")"
lake build
LEAN_PATH=$(lake env printenv LEAN_PATH); export LEAN_PATH
one() { # NAME LO Z COMMAND
  printf 'import Sites\nopen M91\n%s\n' "$4" > "$out/One.lean"
  code=0
  (ulimit -v 9000000; exec timeout 20 lean -j1 "$out/One.lean") > "$out/one.txt" 2>&1 || code=$?
  grep -P '^M91\t' "$out/one.txt" || printf 'M91\t%s\t%s\t%s\t%s\t-\t-\n' "$1" "$2" "$3" "$([ $code = 124 ] && echo over || echo "exit $code")"
}
big=1000000000000000000000000000000
for case in "2 3" "2 300" "2 3000" "2 30000" "2 $big" "300 3" "3000 3" "30000 3" "$big 3"; do
  read -r lo z <<< "$case"
  for s in count total rules exactness search replay member leftOut totalN searchN replayN; do one "$s" "$lo" "$z" "m91_site \"$s\" $lo $z 3"; done
  for w in today "search only" "replay only" boundary; do one "$w" "$lo" "$z" "m91_found \"$w\" $lo $z 3"; done
  for r in any value skipped; do one "show $r" "$lo" "$z" "m91_show \"$r\" $lo $z"; done
  [ "$z" != 3 ] || one "wrong reading" "$lo" "$z" "m91_wrong $lo 3"
done > "$out/times.tsv"
printf 'import Readers\nopen M91\nm91_readers "any" sum.replyAny\nm91_readers "value" sum.reply\n' > "$out/One.lean"
lean "$out/One.lean" > "$out/readers.txt"
rm "$out/One.lean" "$out/one.txt"
