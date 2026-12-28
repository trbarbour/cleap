#!/usr/bin/env bash
# Step M144, after the run and outside its plan: the heartbeats of the two replies for some of the requests that differed by more than 100 ms.
#   scripts/m144/beats.sh DIR NAME…     DIR is that of run.sh, NAME a request such as purse:9
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$(cd "$1" && pwd)
shift
cd "$here"
lake build > /dev/null
{
  sed -n 1,4p "$dir/ask-00.lean"
  for name in "$@"; do
    q="q_${name//[^a-zA-Z0-9]/_}"
    # The definition ends at the first command after it.
    awk -v q="$q" '$0 ~ "^@\\[logic\\] def " q " " {on=1} /^m135_time/ {on=0} on' "$dir"/ask-*.lean
    grep -hm1 "^m135_time \"$name|find\"" "$dir"/ask-*.lean | sed -E 's/^m135_time "([^|]*)\|find" [0-9]+ #logic_neg_find/m144_beats "\1"/'
  done
} > "$dir/beats.lean"
lake env lean -Dbackward.match.sparseCases=false "$dir/beats.lean" | grep BEATS
