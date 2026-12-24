#!/usr/bin/env bash
# Step CAF1 (doc/TASK-CAF1.md, doc/reports/REPORT-CAF1.md): which defects of Cubical Agda does a compiler have? Run by
# hand; CI and the study's own check don't use it. It works on copies and leaves nothing in the checkout.
#
#     agda/caf1/run.sh observe               every probe, compiler and mode, as a table; compared with recorded/observed.txt
#     agda/caf1/run.sh judge <compiler>...   may this compiler be relied on? Fails if it accepts a contradiction, prints
#                                            a wrong answer, or refuses a control. Without a name: all of them
#     agda/caf1/run.sh exposure              what the pilot's roots depend on, and which guards of the pilot notice what
#     agda/caf1/run.sh pilot <compiler>      the pilot's tests under another compiler, with the library changes it needs
#
# The compilers are those of toolchain.nix: pin v290 before8974 fix8974 master fix9031 fix9032 allFixes. The first run
# builds six of them, which takes about an hour on four cores. To judge a compiler of your own, name its `bin/agda`.
#
# `observe` records history. It never fails because a defect is gone, and only `judge` is a criterion.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
if [ -z "${CLEAP_AGDA_CAF1:-}" ]; then
  command -v nix-shell >/dev/null || { echo "caf1: needs Nix (https://nixos.org/download)" >&2; exit 1; }
  exec nix-shell --pure "$here/toolchain.nix" -A shell --run "$(printf '%q ' "$here/run.sh" "$@")"
fi
fail() { echo "caf1: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
export here tmp

# The compiler's absolute path, since the probes run in other directories.
agda_of() {
  local agda
  if [[ $1 = */* ]]; then agda=$(realpath -ms -- "$1"); else agda=$COMPILERS/$1/bin/agda; fi
  [ -x "$agda" ] || fail "no compiler at $agda"
  echo "$agda"
}

# probe <agda> <directory> <module>: "accepted", or the error's name and the file and line where it is
probe() {
  local out
  if out=$(cd "$2" && "$1" --no-libraries -W noUnsupportedIndexedMatch -i . "$3.agda" 2>&1); then echo accepted; return; fi
  sed -nE 's#^(.*/)?([A-Za-z0-9]+\.agda):([0-9]+)[.,].*error: \[([A-Za-z.]+)\].*#\4 \2:\3#p' <<<"$out" | head -1 | grep . \
    || echo "failed: $(tr '\n' ' ' <<<"$out" | cut -c1-200)"
}
export -f probe

declare -A mode_options=(
  [compatible]="--cubical-compatible" [compatible,erasure]="--cubical-compatible --erasure" [withoutK,erasure]="--without-K --erasure"
  [erased]="--erased-cubical" [erased,erasure]="--erased-cubical --erasure" [full]="--cubical" [full,erasure]="--cubical --erasure"
  [noglue]="--cubical=no-glue" [noglue,erasure]="--cubical=no-glue --erasure")
# A copy of the probes in which every file is in one mode.
in_mode() { cp "$here"/probes/*.agda "$2"; sed -i "1s/.*/{-# OPTIONS --safe ${mode_options[$1]} #-}/" "$2"/*.agda; }

one_mode="FaceDistinct FaceEqualDropped FaceEqualKept IntervalNotBoolean I9032 GlueSmall I9031 LiftedGlue SameLevelGlue I8974Glue I8974HComp GlueAgree ErasedMatch ErasedIndex ErasedMatchInErased"
# These have files in different modes, so they are checked as written.
as_written="From9032 From9031 From8974Glue From8974HComp I6990Proof Explicit"
programs="MainI9032 MainI6990 MainExplicit"

# table <name of the compiler>: its part of the table
table() {
  local name=$1 agda mode p f dir
  agda=$(agda_of "$name")
  for mode in compatible compatible,erasure withoutK,erasure erased erased,erasure full full,erasure noglue noglue,erasure; do
    dir=$(mktemp -d -p "$tmp"); in_mode "$mode" "$dir"
    for f in $one_mode; do echo "$name $mode $f $(probe "$agda" "$dir" "$f")"; done
    rm -r "$dir"
  done
  dir=$(mktemp -d -p "$tmp"); cp "$here"/probes/*.agda "$here"/programs/*.agda "$dir"
  for f in $as_written; do echo "$name as-written $f $(probe "$agda" "$dir" "$f")"; done
  for p in $programs; do
    if f=$(cd "$dir" && "$agda" --no-libraries -W noUnsupportedIndexedMatch -i . --compile "$p.agda" 2>&1)
    then echo "$name as-written $p proved false, prints $("$dir/$p")"
    else echo "$name as-written $p not compiled: $(sed -nE 's/.*error: \[([A-Za-z.]+)\].*/\1/p' <<<"$f" | head -1)"; fi
  done
}

observe() {
  local c
  for c in pin v290 before8974 fix8974 master fix9031 fix9032 allFixes; do table "$c" > "$tmp/table-$c" & if (( $(jobs -rp | wc -l) >= 4 )); then wait -n; fi; done
  wait
  for c in pin v290 before8974 fix8974 master fix9031 fix9032 allFixes; do cat "$tmp/table-$c"; done | tee "$tmp/table"
  if diff "$here/recorded/observed.txt" "$tmp/table" >&2; then echo "as recorded in recorded/observed.txt" >&2; else echo "caf1: differs from recorded/observed.txt, above" >&2; fi
}

judge() {
  local c bad=0 lines
  [ $# -gt 0 ] || set -- pin v290 before8974 fix8974 master fix9031 fix9032 allFixes
  for c; do
    table "$c" > "$tmp/judged"
    # What must be refused: a contradiction, its first false step, or a wrong answer. What `--without-K` alone accepts
    # doesn't count, since a module in a Cubical mode can't import one in that mode.
    lines=$(grep -E ' (IntervalNotBoolean|I9032|I9031|GlueSmall|FaceEqualDropped|I8974Glue|I8974HComp|ErasedMatch|ErasedIndex) accepted$| (From[0-9A-Za-z]+|I6990Proof) accepted$|prints true$' <(grep -v " withoutK,erasure " "$tmp/judged") || true)
    # The controls survive, in the modes that have what they use.
    lines+=$(awk '
      ($2=="full" || $2=="full,erasure") && $3 ~ /^(FaceDistinct|LiftedGlue|SameLevelGlue|GlueAgree)$/ && $4!="accepted" { print "\ncontrol refused: " $0 }
      $3=="ErasedMatchInErased" && $2 ~ /^(compatible|erased),erasure$/ && $4!="accepted" { print "\ncontrol refused: " $0 }
      $3=="Explicit" && $4!="accepted" { print "\ncontrol refused: " $0 }
      $3=="MainExplicit" && $0 !~ /prints false$/ { print "\ncontrol refused: " $0 }
      / failed: / { print "\nno verdict: " $0 }' "$tmp/judged")
    if [ -z "$lines" ]; then echo "$c: no defect found by these probes"; else echo "$c: NOT to be relied on"; sed 's/^/  /' <<<"$lines"; bad=1; fi
  done
  return $bad
}

case "${1:-}" in
  observe) observe ;;
  judge) shift; judge "$@" ;;
  exposure) "$here/exposure.sh" ;;
  pilot) [ $# = 2 ] || fail "pilot needs a compiler"; "$here/pilot.sh" "$(agda_of "$2")" ;;
  *) fail "say observe, judge, exposure or pilot" ;;
esac
