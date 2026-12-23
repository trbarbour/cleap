#!/usr/bin/env bash
# The Agda study's whole check (doc/TASK-CA0.md; doc/CHECKS.md, CA0). From a clean checkout, with Nix installed:
#
#     agda/scripts/check.sh
#
# It enters the toolchain that agda/toolchain.nix pins and works on a copy, so it leaves nothing in the checkout. It
# checks every Agda file under agda/src, each with --safe and with warnings as errors; and every file under
# agda/test/refused must be refused with the error that its line `-- expect:` names and, where it has a line `-- because:`, with that text.
# Step CA1 adds the routes: the core is checked in three modes from the same text, one option apart, compiled where the
# backend allows it, and run; answers and generated code must be those in agda/expected. CI's job `agda` runs this and
# nothing else, so everything that it depends on is under agda/ (scripts/change_routes.py rests on that).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)

if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  command -v nix-shell >/dev/null || { echo "agda check: needs Nix (https://nixos.org/download)" >&2; exit 1; }
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q' "$here/scripts/check.sh")"
fi

fail() { echo "agda check: $*" >&2; exit 1; }

# A link could make the check read a file that a change elsewhere in the repository edits.
links=$(find "$here" -type l)
[ -z "$links" ] || fail "symbolic links aren't allowed under agda/: $links"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/test" "$here/cleap-agda.agda-lib" "$tmp/"
cd "$tmp"
unset AGDA_DIR AGDA_EXEC_OPTIONS       # no settings and no libraries of the user's: the pinned agda brings its own list
export HOME="$tmp/home"; mkdir "$HOME"

agda --version
agda_files() { find "$1" -type f \( -name '*.agda' -o -name '*.lagda' -o -name '*.lagda.*' \) | LC_ALL=C sort; }
# The options are the library file's: given on the command line they would hold for the Cubical library too, and Agda
# would check it again each time. That they are in force is shown by test/refused/Postulate.agda.
grep -qx 'flags: --safe -W error' cleap-agda.agda-lib || fail "cleap-agda.agda-lib must have the line 'flags: --safe -W error'"

# The source meaning is a second opinion on the runtime only while it doesn't use it (step CA2; L15).
if used=$(grep -rnE '^ *(open )?import ' src/Meaning | grep -vE 'import (Kics\.(Base|Bag)|Meaning\.[A-Za-z]+)( |$)'); then
  fail "src/Meaning imports more than Kics.Base, Kics.Bag and itself: $used"
fi

mapfile -t good < <(agda_files src)
[ "${#good[@]}" -gt 0 ] || fail "no Agda file under agda/src"
for f in "${good[@]}"; do
  # The routes below don't use that library file, so each source asks for --safe itself.
  head -1 "$f" | grep -q -- '--safe' || fail "$f doesn't ask for --safe on its first line"
  agda "$f" || fail "$f is not accepted"
done

mapfile -t bad < <(agda_files test/refused)
[ "${#bad[@]}" -gt 0 ] || fail "no Agda file under agda/test/refused"
for f in "${bad[@]}"; do
  want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f")
  [ -n "$want" ] || fail "$f has no line '-- expect: <error>'"
  if out=$(agda "$f" 2>&1); then fail "$f is accepted; expected $want"; fi
  grep -qF "[$want]" <<<"$out" || fail "$f is refused, but not with $want: $out"
  why=$(sed -n 's/^-- because: //p' "$f")
  grep -qF -- "$why" <<<"$out" || fail "$f is refused, but not because '$why': $out"
done

# The answers of each line in increasing order: the contract compares multisets.
sort_answers() {
  local name status answers
  while read -r name status answers; do
    echo "$name $status $(tr ' ' '\n' <<<"$answers" | LC_ALL=C sort | tr '\n' ' ')" | sed 's/ *$//'
  done
}

# route <mode> <"compiles", or the error with which the backend refuses>
route() {
  local mode=$1 want=$2 f out
  mkdir "$tmp/route-$mode"; cd "$tmp/route-$mode"
  cp -r "$here/src" "$here/driver" .
  rm -r src/Univalence src/Smoke.agda
  # The driver postulates `putStrLn`, so this library file can't say --safe.
  printf 'name: route\ninclude: src driver\nflags: -W error\n' > route.agda-lib
  grep -rl -- '--cubical-compatible' src driver | xargs sed -i "s/--cubical-compatible/--$mode/"
  while IFS= read -r f; do
    grep -q -- "--$mode #-}" "$f" || fail "$mode: $f isn't in this mode"
    out=$(agda "$f" 2>&1) || fail "$mode: $f is not accepted: $out"
  done < <(agda_files src)
  if out=$(agda --compile --compile-dir=out driver/Main.agda 2>&1); then
    [ "$want" = compiles ] || fail "$mode: compiled; expected $want"
    ./out/Main > printed
    sed '/^-- generated$/,$d' printed | sort_answers | diff "$here/expected/answers.txt" - || fail "$mode: other answers"
    sed '1,/^-- generated$/d' printed | diff "$here/expected/generated.txt" - || fail "$mode: other generated code"
    echo "route $mode: accepted, compiled, and printed the expected answers and code"
  else
    grep -qF "[$want]" <<<"$out" || fail "$mode: not compiled, but not with $want: $out"
    echo "route $mode: accepted, not compiled as expected ($want)"
  fi
}

# The routes share nothing, so they run at the same time.
route cubical-compatible compiles & a=$!
route erased-cubical compiles & b=$!
route cubical CubicalCompilationNotSupported & c=$!
bad_routes=0
for p in $a $b $c; do wait "$p" || bad_routes=1; done
[ "$bad_routes" = 0 ] || fail "a route failed"

echo "agda check: ${#good[@]} files accepted, ${#bad[@]} refused as expected"
