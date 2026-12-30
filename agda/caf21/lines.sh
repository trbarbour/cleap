#!/usr/bin/env bash
# When each study job checked which directory: lines.sh DIR LOGS JOBS (step CAF21). DIR is what caf17/collect.sh made. It only reads (GET).
#   LOGS/RUN-studiesN.txt   of the log of each study job of a run in which JOBS of them succeeded: its lines about directories
# CAF20's lines.sh, for any number of jobs.
set -euo pipefail
dir=$1 logs=$2 jobs=$3
mkdir -p "$logs"
fetch() {
  [ ! -s "$3" ] || return 0
  gh api "repos/trbarbour/cleap/actions/jobs/$1/logs" | grep -a '/group-\| sources; groups ' > "$3.part"
  mv "$3.part" "$3"
}
export -f fetch
for f in "$dir"/jobs/*.jsonl; do
  run=$(basename "$f" .jsonl)
  mine=$(jq -r --arg run "$run" 'select((.name | startswith("agda (studies")) and .conclusion == "success" and .started_at >= .created_at) | "\(.id) \($run)-\(.name[6:-1])"' "$f" | sort -u -k2,2)
  [ "$(grep -c . <<< "$mine" || true)" != "$jobs" ] || printf '%s\n' "$mine"
done | while read -r id name; do echo "$id $name $logs/$name.txt"; done | xargs -P 8 -L1 bash -euo pipefail -c 'fetch "$@"' _
echo "$(find "$logs" -name '*.txt' | wc -l) logs"
