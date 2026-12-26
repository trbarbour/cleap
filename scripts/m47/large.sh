#!/usr/bin/env bash
# Step M47: large inputs of `sum2`, by today's command and by the run, each in a process with 50 s and 9 GB.
#   large.sh DIR      writes DIR/large.tsv: request, size, command, exit code (124: over the time), milliseconds of the process, first line of the output
# run.sh sets LEAN_PATH.
set -uo pipefail
out=$1
one() { # request, size, command
  local ask file code start
  if [ "$1" = value ]; then ask="reply (Request.value (sum2.input 2) (.ofNat $2))"; else ask="replyAny (Request.any (sum2.input $2))"; fi
  file="$out/large_$1.lean"
  printf 'import Compare\nopen Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M5Client\n%s sum2.%s full\n' "$3" "$ask" > "$file"
  start=$(date +%s%N)
  (ulimit -v 9000000; timeout 50 lean -j1 -Dbackward.match.sparseCases=false "$file") > "$file.out" 2>&1
  code=$?
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$code" "$((($(date +%s%N) - start) / 1000000))" "$(head -1 "$file.out" | sed 's/^.*error: /error: /' | cut -c1-90)"
}
for request in value any; do
  for size in 10 1000 3000 10000 30000 100000 1000000; do
    for command in '#logic_neg_show' m47_show; do one "$request" "$size" "$command"; done
  done
done > "$out/large.tsv"
