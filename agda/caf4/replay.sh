#!/usr/bin/env bash
# Replay of the example under four policies for warnings. It needs bash, Agda and GHC, and nothing else.
#
#     ./replay.sh [agda] [directory for the logs]
#
# Every policy gets a new directory and an empty configuration, so nothing is reused. The table goes to standard output:
#
#     policy  stage  exit code  result
#
# where the result of a check is `accepted`, `accepted, with the warning`, or the name and place of the first error, and
# that of a run is what was printed. Exit code: 0 if the table is the one expected for a compiler that has the defect
# (expected.tsv), 1 if every control holds but the table differs, 2 if a control fails, so that nothing is decided.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
agda=$(command -v "${1:-agda}") || { echo "replay: no Agda at '${1:-agda}'" >&2; exit 2; }
agda=$(realpath -s "$agda")
command -v ghc >/dev/null || { echo "replay: no ghc on the PATH" >&2; exit 2; }
if [ $# -ge 2 ]; then
  mkdir -p "$2"; logs=$(realpath "$2")
  [ -z "$(ls -A "$logs")" ] || { echo "replay: $logs isn't empty" >&2; exit 2; }
else logs=$(mktemp -d); fi
export LC_ALL=C.UTF-8 AGDA_DIR=$logs/no-configuration
mkdir "$AGDA_DIR"; unset AGDA_EXEC_OPTIONS
warning=UnsupportedIndexedMatch

{ "$agda" --version; ghc --version; uname -srm; } | tee "$logs/versions" >&2

row() { printf '%s\t%s\t%s\t%s\n' "$policy" "$1" "$2" "$3" | tee -a "$logs/table.tsv"; }

# check <stage> <module> [option]...: runs Agda and reports. The log keeps the command and all that Agda said.
check() {
  local stage=$1 module=$2 log=$dir/$1.log code=0 result; shift 2
  echo "\$ agda${options:+ $options}${*:+ $*} $module.agda" > "$log"
  # $options is split on purpose.
  (cd "$dir/src" && "$agda" $options "$@" "$module.agda") >> "$log" 2>&1 || code=$?
  if [ $code -ne 0 ]; then
    # With `-W error` Agda prints the warning as usual, and fails.
    result=$(sed -nE 's#^(.*/)?([A-Za-z]+\.agda):([0-9]+)[.,][^ ]*: (error: \[|warning: -W\[no\])([A-Za-z.]+).*#refused: \5 at \2:\3#p' "$log" | head -1)
    result=${result:-failed, see the log}
  elif grep -qF -- "-W[no]$warning" "$log"; then result='accepted, with the warning'
  else result=accepted; fi
  row "$stage" $code "$result"
  return $code
}

# program <stage> <module>: compiles the module with the GHC backend and runs the program that this made.
program() {
  local out code=0
  [ ! -e "$dir/src/$2" ] || { echo "replay: a program from before is in the way" >&2; exit 2; }
  check "$1: compile" "$2" --compile || return 0
  [ -x "$dir/src/$2" ] || { row "$1: run" - 'no program was made'; return 0; }
  out=$("$dir/src/$2" 2> "$dir/$1.stderr") || code=$?
  row "$1: run" $code "$out"
}

for policy in default error override quiet; do
  dir=$logs/$policy; mkdir -p "$dir/src"; cd "$dir/src"
  # The modules that prove things come first, alone. The ones that print aren't there yet.
  cp "$here"/example/{Unbox,Swap,Flipped,Control}.agda .
  options=--no-libraries
  case $policy in
    default) ;;                                                                  # what a user gets
    error|override) options=; printf 'include: .\nflags: -W error\n' > example.agda-lib ;; # for the whole project
    quiet) options="--no-libraries -W no$warning" ;;                              # the warning switched off for all
  esac
  if [ $policy = override ]; then                                                # one module makes an exception for itself
    sed -i "1s/ #-}/ -WnoUnsupportedIndexedMatch #-}/" Unbox.agda
    diff -u --label a/Unbox.agda --label b/Unbox.agda "$here/example/Unbox.agda" Unbox.agda > "$dir/override.diff" || [ $? = 1 ]
  fi
  check 'the match' Unbox || true
  check 'control: proof' Control || true
  proved=0; check 'proof of false' Flipped || proved=$?
  cp "$here"/example/{Print,Main,MainControl,MainTrue,MainFalse}.agda .
  program 'literal true' MainTrue
  program 'literal false' MainFalse
  program control MainControl
  [ $proved -ne 0 ] || program program Main       # without the proof there is nothing to contradict
done

# The controls must hold under every policy: accepted without the warning, and the right Boolean printed.
broken=0
for policy in default error override quiet; do
  while IFS=$'\t' read -r stage code result; do
    grep -qxF "$policy"$'\t'"$stage"$'\t'"$code"$'\t'"$result" "$logs/table.tsv" ||
      { echo "replay: $policy: expected '$stage' to give '$result'" >&2; broken=1; }
  done <<'END'
control: proof	0	accepted
literal true: compile	0	accepted
literal true: run	0	true
literal false: compile	0	accepted
literal false: run	0	false
control: compile	0	accepted
control: run	0	false
END
done
echo "replay: the logs are in $logs" >&2
[ $broken = 0 ] || { echo "replay: a control failed, so this decides nothing" >&2; exit 2; }
if diff "$here/expected.tsv" "$logs/table.tsv" >&2; then echo "replay: as expected for a compiler with the defect" >&2
else echo "replay: the controls hold, but the table differs from the expected one" >&2; exit 1; fi
