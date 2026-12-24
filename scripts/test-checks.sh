#!/usr/bin/env bash
# Self-test of the CI checks: each must reject its fixtures, so that a check that silently passes everything is
# caught. See doc/CHECKS.md.
#
# One file for each section or step (step I10.3, doc/TASK-I10.md K4): scripts/checks.d/<number>-<name>.sh, run in
# sorted order, each in a process of its own. Its first line states its group, `# group: a`, `b`, `c` or `d`; its second
# sources scripts/checks-lib.sh. To add a test, add a file: two changes that each add one never conflict.
#
# Usage: scripts/test-checks.sh [all|a|b|c|d]   run every file, or one group (CI runs the groups as parallel jobs)
#        scripts/test-checks.sh --list [DIR]    only check the directory; print each file with its group
# A file with no group, an unknown group, or a name that isn't <number>-<name>.sh fails before anything runs. The
# groups share no state; each assumes the default targets are built. Keep them of about equal length.
set -euo pipefail
cd "$(dirname "$0")/.."

fail() { echo "test-checks: $*" >&2; exit 1; }

# Prints "GROUP FILE" for each file of the directory $1, in sorted order; fails on a file that states no known group.
list_checks() {
  local f n=0 group
  shopt -s nullglob dotglob
  for f in "$1"/*; do
    [[ -f $f && $(basename "$f") =~ ^[0-9]{3}-[A-Za-z0-9-]+\.sh$ ]] || fail "$f is not named <three digits>-<name>.sh"
    group=$(sed -n '1s/^# group: \([abcd]\)$/\1/p' "$f")
    [ -n "$group" ] || fail "$f does not state its group on its first line (\`# group: a\`, \`b\`, \`c\` or \`d\`)"
    [ "$(sed -n 2p "$f")" = ". scripts/checks-lib.sh" ] || fail "$f does not source scripts/checks-lib.sh on its second line"
    echo "$group $f"
    n=$((n + 1))
  done
  [ "$n" -gt 0 ] || fail "no checks in $1"
}

part=${1:-all}
case "$part" in
  all|a|b|c|d) ;;
  --list) list_checks "${2:-scripts/checks.d}"; exit 0 ;;
  *) echo "usage: test-checks.sh [all|a|b|c|d|--list [DIR]]" >&2; exit 2 ;;
esac

listing=$(list_checks scripts/checks.d)   # a failure here stops the script
ran=0
while read -r group f; do
  [ "$part" = all ] || [ "$part" = "$group" ] || continue
  start=$SECONDS
  bash "$f" </dev/null || fail "$f failed"
  echo "test-checks: $f passed ($((SECONDS - start)) s)"
  ran=$((ran + 1))
done <<<"$listing"
[ "$ran" -gt 0 ] || fail "part $part has no checks"
echo "test-checks: part $part passed ($ran files)"
