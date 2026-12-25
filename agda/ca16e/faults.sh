#!/usr/bin/env bash
# Step CA16E: is a fault of the generator noticed by this step's regression test? From a checkout with Nix installed.
#
#     agda/ca16e/faults.sh                      everything, about 7 minutes on one processor
#     agda/ca16e/faults.sh none|<fault>...      these copies of the generator
#     agda/ca16e/faults.sh selftest             does the script itself notice a wrong expectation? (1 minute)
#
# The faults are the five patches in agda/ca13f/faults that the generator doesn't refuse. Each goes into a copy of the
# sources. There every form is declared again and asked once, and what is expected below must be accepted as an
# equation. `none` is a copy without a fault. Nothing is written into the checkout.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca16e/faults.sh" "$@")"
fi
fail() { echo "ca16e: $*" >&2; exit 1; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"

# copy <fault>: a fresh copy with this fault, without the comparisons of CA13F, which would stop it before ours
copy() {
  rm -rf "$tmp/copy"; mkdir "$tmp/copy"; cd "$tmp/copy"
  cp -r "$here/src" "$here/clients" "$here/cleap-agda.agda-lib" .
  if [ "$1" != none ]; then patch -s -p1 < "$here/ca13f/faults/$1.patch"; fi
  grep -q '^ignoring-term :' clients/CA13F/Binders.agda || fail "CA13F.Binders has no line 'ignoring-term :' any more"
  sed -i '/^ignoring-term :/,$d' clients/CA13F/Binders.agda
}

# asked <module> <list> <values> <verdicts> <runs>: one letter for each form, in the order ignoring, asking, unread,
# drawn, renamed, inside, deep, oneDraw, twoDraws, passed.
#   verdicts: . the term is right, t another term, a another term with other answers at these values
#   runs:     . the program returns what is meant, x it doesn't
asked() {
  local letter verdicts='' runs=''
  for letter in $(grep -o . <<<"$4"); do
    case $letter in .) verdicts+='right ∷ ';; t) verdicts+='other-term ∷ ';; a) verdicts+='other-answers ∷ ';; *) fail "no verdict '$letter'";; esac
  done
  for letter in $(grep -o . <<<"$5"); do
    case $letter in .) runs+='true ∷ ';; x) runs+='false ∷ ';; *) fail "no run '$letter'";; esac
  done
  cat > clients/CA16E/Asked.agda <<EOF
{-# OPTIONS --safe --cubical-compatible #-}
module CA16E.Asked where
open import Kics.Base
open import CA16E.Regression
open import CA16E.$1 using ($2)
_ : verdicts $3 $2 ≡ $verdicts[]
_ = refl
_ : runs $3 $2 ≡ $runs[]
_ = refl
EOF
  agda clients/CA16E/Asked.agda > out.txt 2>&1 || fail "$part, $2: not as expected: $(grep -v '^ *Checking ' out.txt)"
}
in_order() { asked Further in-order '(0 , 2 , 1)' "$@"; }
rotated()  { asked Rotated rotated  '(1 , 0 , 2)' "$@"; }

run() {
  part=$1
  case $1 in
    none)             copy none; in_order .......... ..........; rotated .......... .......... ;;
    outer-as-inner)   copy "$1"; in_order .a.aaaaa.. .x.xxxxx..; rotated .a.aaaaa.. .x.xxxxx.. ;;
    exchanged)        copy "$1"; in_order ataaaaaa.. x.xxxxxx..; rotated ataaaaaa.. x.xxxxxx.. ;;
    bounds-exchanged) copy "$1"; in_order attaaaaa.. x..xxxxx..; rotated ..taaaaa.. ...xxxxx.. ;;
    redrawn-nested)   copy "$1"; in_order ttttttta.. .......x..; rotated ttttttta.. .......x.. ;;
    inlined)
      copy "$1"; in_order ....a.aaa. ....x.xxx.
      # In the other order the same fault leaves a variable without a binder, and the generator refuses the form.
      if agda clients/CA16E/Rotated.agda > out.txt 2>&1; then fail "$1: the rotated forms are accepted"; fi
      for text in '[GenericDocError]' 'clause 1 of renamed, `renamed c t b`, is not in the source language' 'a variable that no pattern binds'; do
        tr -s '\n ' ' ' < out.txt | grep -qF -- "$text" || fail "$1: refused, but not for '$text': $(cat out.txt)"
      done ;;
    *) fail "no such part: $1" ;;
  esac
  echo "ca16e: $1 is as expected"
}

# A wrong letter must be found, in a verdict and in a run; so must a fault where none is expected.
selftest() {
  local out
  part=selftest; copy none
  if out=$( (in_order .........t ..........) 2>&1 ); then fail "a wrong verdict isn't noticed"; fi
  grep -qF '[UnequalTerms]' <<<"$out" || fail "a wrong verdict is noticed for another reason: $out"
  if out=$( (in_order .......... x.........) 2>&1 ); then fail "a wrong run isn't noticed"; fi
  grep -qF '[UnequalTerms]' <<<"$out" || fail "a wrong run is noticed for another reason: $out"
  copy redrawn-nested
  if out=$( (in_order .......... ..........) 2>&1 ); then fail "a fault isn't noticed"; fi
  grep -qF '[UnequalTerms]' <<<"$out" || fail "a fault is noticed for another reason: $out"
  if out=$( (run unknown) 2>&1 ); then fail "an unknown part is accepted"; fi
  echo "ca16e: the script notices a wrong expectation"
}

[ $# -gt 0 ] || set -- none outer-as-inner exchanged bounds-exchanged redrawn-nested inlined selftest
for part; do
  if [ "$part" = selftest ]; then selftest; else run "$part"; fi
done
