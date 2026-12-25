#!/usr/bin/env bash
# Step CA13F: the whole step again, from a checkout with Nix installed.
#
#     agda/ca13f/replay.sh                    everything, about 6 minutes on four processors
#     agda/ca13f/replay.sh clean|<fault>...   these parts of it
#
# `clean` checks this step's modules and refusals, and that what is expected is imported from the source language alone.
# Each fault is a patch in faults/, put into a copy of the sources. For the five faults that the generator accepts, a file in
# probes/ shows that the registry's check passes and that both translations hold the same mistake, and each comparison
# of this step that should notice must be refused at its own line. Three faults are refused by the generator itself;
# there the diagnostic is checked. Nothing is written into the checkout.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca13f/replay.sh" "$@")"
fi
fail() { echo "ca13f: $*" >&2; exit 1; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"

accepted() { agda "$1" > out.txt 2>&1 || fail "$part: $1 is not accepted: $(grep -v '^ *Checking ' out.txt)"; }
# refused <file> <error> <text>...: refused with that error, and each text is in the message
refused() {
  local f=$1 want=$2; shift 2
  if agda "$f" > out.txt 2>&1; then fail "$part: $f is accepted"; fi
  grep -qF "[$want]" out.txt || fail "$part: $f is refused, but not with $want: $(cat out.txt)"
  for text; do grep -qF -- "$text" out.txt || fail "$part: $f is refused, but not for '$text': $(cat out.txt)"; done
}
copy() {
  mkdir "$tmp/$part"; cd "$tmp/$part"
  cp -r "$here/src" "$here/clients" "$here/test" "$here/cleap-agda.agda-lib" .
}
fault() { copy; patch -s -p1 < "$here/ca13f/faults/$1.patch"; }

# What is expected may know the source language and this step's own expectation, and nothing else of the study.
alone() {
  agda --dependency-graph=graph.dot "$1" > out.txt
  local others
  others=$(sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' graph.dot | grep -vxE 'CA13F\.(Spec|Wrong|Reference)|Meaning\.Demand|Kics\.(Base|Bag)|Agda\.(Primitive|Builtin\.[A-Za-z]+)' || true)
  [ -z "$others" ] || fail "$1 reaches $others"
}

# noticed <probe> <form>: both translations of the two queries hold the mistake, and all of this step's comparisons notice.
noticed() {
  cp "$here/ca13f/probes/$1.agda" clients/CA13F/
  accepted "clients/CA13F/$1.agda"
  accepted clients/CA13F/Elaborated.agda                # before the shared reader nothing has changed
  refused clients/CA13F/Reified.agda UnequalTerms 'changeᴱ ≡ Spec.change'
  refused clients/CA13F/Lifted.agda UnequalTerms 'changeᴸ ≡ change-program'
  refused clients/CA13F/Observed.agda UnequalTerms 'change-run 4 2 1'
  refused clients/CA13F/Binders.agda UnequalTerms "$2"
  # The other query by itself: `change`'s lines taken out
  sed -i '/^change-term/d' clients/CA13F/Reified.agda
  refused clients/CA13F/Reified.agda UnequalTerms 'redrawnᴱ ≡ Spec.redrawn'
  sed -i '/^change-lifted/d' clients/CA13F/Lifted.agda
  refused clients/CA13F/Lifted.agda UnequalTerms 'redrawnᴸ ≡ redrawn-program'
}

run() {
  part=$1
  case $1 in
    clean)
      copy
      for f in clients/CA13F/*.agda; do accepted "$f"; done
      for f in test/refused/CA13F/*.agda; do
        refused "$f" "$(sed -n 's/^-- expect: //p' "$f")" "$(sed -n 's/^-- because: //p' "$f")"
      done
      for m in Spec Wrong Reference; do alone "clients/CA13F/$m.agda"; done ;;
    outer-as-inner)   fault "$1"; noticed OuterAsInner 'askingᴱ ≡ Spec.asking' ;;
    exchanged)        fault "$1"; noticed Exchanged 'ignoringᴱ ≡ Spec.ignoring' ;;
    bounds-exchanged) fault "$1"; noticed BoundsExchanged 'ignoringᴱ ≡ Spec.ignoring' ;;
    redrawn-nested)   fault "$1"; noticed RedrawnNested 'ignoringᴱ ≡ Spec.ignoring' ;;
    inlined)
      fault "$1"
      cp "$here/ca13f/probes/Inlined.agda" clients/CA13F/
      for m in Inlined Elaborated Reified Lifted Observed; do accepted "clients/CA13F/$m.agda"; done
      refused clients/CA13F/Binders.agda UnequalTerms 'renamedᴱ ≡ Spec.renamed' ;;
    redrawn)          fault "$1"; refused src/Kics/Examples.agda GenericDocError 'clause 2 of shared' 'it calls itself more than once' ;;
    redrawn-unmarked) fault "$1"; refused src/Kics/Examples.agda GenericDocError 'a call that can choose occurs more than once' 'The call is to coin' ;;
    no-room)          fault "$1"; refused src/Kics/Examples.agda GenericDocError 'contractedᴸ is not what is generated for contracted' ;;
    *) fail "no part '$1'" ;;
  esac
  echo "ca13f: $1 as expected"
}

[ $# -gt 0 ] || set -- clean outer-as-inner exchanged bounds-exchanged redrawn-nested inlined redrawn redrawn-unmarked no-room
export here tmp; export -f run fail accepted refused copy fault alone noticed
printf '%s\n' "$@" | xargs -P "$(nproc)" -I{} bash -euo pipefail -c 'run "$1"' _ {} || fail "a part failed"
echo "ca13f: $# parts passed"
