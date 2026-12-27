#!/usr/bin/env bash
# What GitHub says of the CI runs from FROM on: collect.sh FROM TO DIR, times as 2026-12-27T05:00:00Z (step CAF17).
# It only reads (GET). `shards.py read DIR` then makes recorded/*.tsv. Run it again later with another DIR for more runs.
#   DIR/runs.jsonl        one run a line
#   DIR/jobs/RUN.jsonl    the jobs of all attempts of a finished run, one a line
#   DIR/logs/JOB.txt      of the log of a study job that succeeded or was stopped at the limit: its machine's region and image, the commit, the first check, the first group and the last word
set -euo pipefail
from=$1 to=$2 dir=$3 repo=repos/trbarbour/cleap/actions
mkdir -p "$dir/jobs" "$dir/logs"

# GitHub lists at most 1,000 runs for one question, so ask for each hour.
start=$(date -ud "$from" +%s) end=$(date -ud "$to" +%s)
: > "$dir/runs.jsonl"
for ((t = start; t < end; t += 3600)); do
  last=$((t + 3599 < end ? t + 3599 : end))
  hour=$(date -ud "@$t" +%FT%TZ)..$(date -ud "@$last" +%FT%TZ)
  for ((page = 1; ; page++)); do
    lines=$(gh api "$repo/runs?created=$hour&per_page=100&page=$page" --jq '.workflow_runs[] | {id, name, head_branch, head_sha, created_at, status, conclusion}')
    [ -z "$lines" ] || printf '%s\n' "$lines" >> "$dir/runs.jsonl"
    [ "$(grep -c . <<< "$lines" || true)" = 100 ] || break
  done
done

jobs_of() {
  local page lines
  [ ! -s "$2/jobs/$1.jsonl" ] || return 0
  : > "$2/jobs/$1.part"     # an interrupted collection may have left some pages
  for ((page = 1; ; page++)); do
    lines=$(gh api "$3/runs/$1/jobs?filter=all&per_page=100&page=$page" --jq '.jobs[] | {id, name, run_attempt, created_at, started_at, completed_at, conclusion}')
    [ -z "$lines" ] || printf '%s\n' "$lines" >> "$2/jobs/$1.part"
    [ "$(grep -c . <<< "$lines" || true)" = 100 ] || break
  done
  mv "$2/jobs/$1.part" "$2/jobs/$1.jsonl"
}
log_of() {
  [ ! -s "$2/logs/$1.txt" ] || return 0
  gh api "$3/jobs/$1/logs" | awk '/Z (Region|Image): / || /HEAD is now at / || (/ Checking / && !any++) || (/ Checking .*\/group-/ && !group++) || / sources; groups /' > "$2/logs/$1.part"
  mv "$2/logs/$1.part" "$2/logs/$1.txt"
}
export -f jobs_of log_of
jq -r 'select(.status == "completed") | .id' "$dir/runs.jsonl" | xargs -P 6 -I{} bash -euo pipefail -c 'jobs_of "$@"' _ {} "$dir" "$repo"
cat "$dir"/jobs/*.jsonl | jq -r 'select((.name | startswith("agda (studies")) and .conclusion != null and .started_at >= .created_at)
    | select(.conclusion == "success" or (.completed_at | fromdate) - (.started_at | fromdate) >= 1785) | .id' \
  | xargs -P 8 -I{} bash -euo pipefail -c 'log_of "$@"' _ {} "$dir" "$repo"
echo "$(grep -c . "$dir/runs.jsonl") runs, $(find "$dir/jobs" -name '*.jsonl' | wc -l) finished, $(find "$dir/logs" -name '*.txt' | wc -l) logs of study jobs"
