#!/usr/bin/env bash
# Step M48 (doc/TASK-LEAN-AFTER-654.md): the trial behind doc/reports/REPORT-M48.md. Outside the build and CI.
# **`extend.patch` is adopted** (REPORT-M48, section 9; tests in Cleap/Bridge/M48ConfirmTests.lean). So this runs only on a tree from before that, such as commit b2cd9800.
#   scripts/m48/run.sh DIR    after `lake build`. DIR must not exist. It takes about ten minutes, most of it for two builds. This tree isn't changed.
# For each of the two ways to accept a supplied derivation it copies this tree with its build to DIR/extend or DIR/separate, applies the patch, and there
#   builds everything, with warnings as errors, and step M33's measuring programs;
#   compares the rules of every generated table with this tree's;
#   compares step M33's replies to its client requests with this tree's;
#   makes the requests of extend.lean or separate.lean, and compares what the command says with extend.txt or separate.txt.
# It stops at the first difference.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
[ ! -e "$1" ] || { echo "$1 exists" >&2; exit 1; }
mkdir -p "$1"; out=$(cd "$1" && pwd)
tables() { lake env lean --run scripts/m48/tables.lean; }
replies() { (cd scripts/m33 && lake -q build M33 m33 > "$out/m33.log" 2>&1 && .lake/build/bin/m33 replies client); }
for way in extend separate; do
  cp -a "$root" "$out/$way"
  cd "$out/$way"
  rm -rf .git scripts/m33/.lake
  if [ "$way" = extend ]; then tables > "$out/tables.tsv"; replies > "$out/replies.tsv"; fi
  patch -s -p1 < "scripts/m48/$way.patch"
  lake build --wfail > "$out/$way.log" 2>&1 || { grep -A5 "^error" "$out/$way.log" >&2; exit 1; }
  tables | diff "$out/tables.tsv" -
  replies | diff "$out/replies.tsv" -
  { lake -q lean "scripts/m48/$way.lean" 2>&1 || true; } | sed "s#$out/$way/scripts/m48/##;s#^scripts/m48/##" > "$out/$way.txt"
  diff "scripts/m48/$way.txt" "$out/$way.txt"
  echo "$way: $(wc -l < "$out/tables.tsv") tables and $(wc -l < "$out/replies.tsv") lines of replies are the same, and $way.txt too"
done
