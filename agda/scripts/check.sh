#!/usr/bin/env bash
# Checks the whole Agda study from a clean copy, with the pinned toolchain.
# Needs only Nix. Usage: agda/scripts/check.sh
#
# 1. every module under src/ checks with --safe and with warnings as errors;
# 2. every module under test/refused/ is refused, for the reason it states;
# 3. the core is checked, and compiled where the backend allows it, in three
#    modes from the same text, one option apart;
# 4. each compiled program prints the expected answers and generated code.
set -euo pipefail
export LANG=C.UTF-8 LC_ALL=C.UTF-8

root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

toolchain=$(nix --extra-experimental-features nix-command build --impure --no-link --print-out-paths --file "$root/toolchain.nix")
export PATH="$toolchain/bin:$PATH"
agda --version | head -1

fail() { echo "FAILED: $*" >&2; exit 1; }

# Checks one module; a warning is an error. `-W error` would say the same, but it
# makes Agda check the whole cubical library again (one minute).
check() {
  agda "$1" > "$2" 2>&1 && ! grep -q 'warning: ' "$2" || { cat "$2"; return 1; }
}

# A clean copy: only sources, never interfaces of an earlier run.
stage() {
  mkdir -p "$work/$1"
  (cd "$root" && cp -r kics.agda-lib src driver test "$work/$1/")
  find "$work/$1" -name '*.agdai' -delete
}

# Every module says --safe itself, and the driver is the only one that may not.
while IFS= read -r file; do
  head -1 "$file" | grep -q -- '--safe' || fail "$file does not ask for --safe"
done < <(find "$root/src" "$root/test" -name '*.agda')

echo "== src"
stage base
cd "$work/base"
modules=$(find src -name '*.agda' | sort)
[ -n "$modules" ] || fail "no modules under src"
for file in $modules; do
  check "$file" log || fail "$file"
  echo "ok $file"
done

echo "== refused"
for file in $(find test/refused -name '*.agda' | sort); do
  reason=$(sed -n 's/^-- refused: //p' "$file")
  [ -n "$reason" ] || fail "$file states no reason"
  if agda "$file" > log 2>&1; then fail "$file was accepted"; fi
  grep -qF -- "$reason" log || { cat log; fail "$file was refused for another reason"; }
  echo "ok $file"
done

sort_answers() { awk '{ printf "%s %s", $1, $2; n = split($0, w, " "); m = 0
  for (i = 3; i <= n; i++) v[++m] = w[i]
  for (i = 2; i <= m; i++) { x = v[i]; for (j = i - 1; j > 0 && v[j] > x; j--) v[j+1] = v[j]; v[j+1] = x }
  for (i = 1; i <= m; i++) printf " %s", v[i]; print "" }'; }

route() {
  mode=$1
  echo "== route --$mode"
  stage "$mode"
  cd "$work/$mode"
  rm -r src/Univalence test
  grep -rl -- '--cubical-compatible' src driver | xargs sed -i "s/--cubical-compatible/--$mode/"
  for file in $(find src -name '*.agda' | sort); do
    check "$file" log || fail "$mode: $file"
  done
  echo "ok checks and normalises"
  if agda --compile --compile-dir=out driver/Main.agda > log 2>&1; then
    [ "$2" = compiles ] || fail "$mode compiled, which REPORT-CA1 says it cannot"
    ./out/Main > printed
    sed '/^-- generated$/,$d' printed | sort_answers | diff "$root/expected/answers.txt" - \
      || fail "$mode: answers differ"
    sed '1,/^-- generated$/d' printed | diff "$root/expected/generated.txt" - \
      || fail "$mode: generated code differs"
    echo "ok compiled, ran, printed the expected answers and code"
  else
    [ "$2" = CubicalCompilationNotSupported ] && grep -q "$2" log || { cat log; fail "$mode: compilation"; }
    echo "ok not compiled: $2"
  fi
}

# The routes share nothing, so they run at the same time.
pids=()
for r in cubical-compatible:compiles erased-cubical:compiles cubical:CubicalCompilationNotSupported; do
  (route "${r%%:*}" "${r#*:}") > "$work/${r%%:*}.txt" 2>&1 &
  pids+=("$!:${r%%:*}")
done
bad=
for p in "${pids[@]}"; do
  wait "${p%%:*}" || bad="$bad ${p#*:}"
  cat "$work/${p#*:}.txt"
done
[ -z "$bad" ] || fail "routes:$bad"
echo "all green"
