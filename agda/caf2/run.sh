#!/usr/bin/env bash
# Step CAF2's tools (doc/TASK-CAF2.md; doc/reports/REPORT-CAF2.md). Nothing in the pilot's check or in CI runs them.
#
#     agda/caf2/run.sh roots <root>...        audit these modules of the pilot, given as paths under agda/, and all that they
#                                             import. 0: they are in the compatible core. 1: one isn't. 2: no verdict
#     agda/caf2/run.sh matrix <compiler>...   run the known defects and their controls on these compilers, under both
#                                             policies for warnings; prints the evidence. The compilers: those of CAF1's
#                                             toolchain.nix (pin v290 before8974 fix8974 master fix9031 fix9032 allFixes)
#     agda/caf2/run.sh classify <evidence>    the verdicts. 0: none of the known defects was seen. 1: one is there, or only a
#                                             warning is in its way. 2: undecided, or the evidence isn't complete
#     agda/caf2/run.sh selftest               try both tools on damaged input
#     agda/caf2/run.sh replay                 the self-test, the pin's evidence against the recorded verdicts, the warning of
#                                             issue 6990 switched off, and the audit of the roots in core-roots.txt
#
# It enters the toolchain that toolchain.nix makes from CAF1's pins, and works on copies, so it leaves nothing in the checkout.
# The compilers other than pin and v290 are built from source at the first use, for about ten minutes each.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
usage() { sed -n '4,16s/^# \{0,1\}//p' "${BASH_SOURCE[0]}" >&2; exit 2; }

command=${1:-}; [ $# -eq 0 ] || shift
names=pin
case $command in
  roots|matrix) [ $# -gt 0 ] || usage; [ "$command" = roots ] || names="$*" ;;
  classify) [ $# -eq 1 ] || usage; set -- "$(realpath -- "$1")" ;;
  selftest|replay) [ $# -eq 0 ] || usage ;;
  *) usage ;;
esac

if [ -z "${CLEAP_AGDA_CAF2:-}" ]; then
  command -v nix-shell >/dev/null || { echo "caf2: needs Nix (https://nixos.org/download)" >&2; exit 2; }
  exec nix-shell --pure "$here/toolchain.nix" --argstr names "$names" --run "$(printf '%q ' "$here/run.sh" "$command" "$@")"
fi

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
roots() { caf2 roots "$PILOT" "$COMPILERS/pin/reader" "$here/.." "$tmp" "$@"; }
selftest() { caf2 selftest "$here/recorded/evidence.tsv" "$here/recorded/verdicts.tsv" "$PILOT" "$COMPILERS/pin/reader" "$here/.." "$tmp"; }
# Issue 6990's program under the pilot's own settings, with the warning switched off by the first line of the module at
# fault. Prints what the program prints, which is `true`; the module I6990Proof, imported by it, proves `false`.
switched_off() (
  mkdir "$tmp/off"; cd "$tmp/off"
  cp "$here"/../caf1/probes/*.agda "$here"/../caf1/programs/*.agda .
  printf '%s\n' 'name: off' 'include: .' 'flags: --safe -W error' > off.agda-lib
  if out=$("$COMPILERS/pin/agda" I6990Proof.agda 2>&1); then echo "caf2: the warning is no barrier even without a change" >&2; exit 1; fi
  grep -qF -- '-W[no]UnsupportedIndexedMatch' <<<"$out" || { echo "caf2: refused for another reason: $out" >&2; exit 1; }
  sed -i '1s/ #-}/ -WnoUnsupportedIndexedMatch #-}/' ErasedMatch.agda
  sed -i '/^flags/s/ --safe//' off.agda-lib      # the program itself does input and output; every other module asks for --safe
  "$COMPILERS/pin/agda" -W error I6990Proof.agda >&2
  "$COMPILERS/pin/agda" -W error --compile MainI6990.agda >&2
  ./MainI6990
)
matrix() { caf2 matrix "$here" "$tmp" "$COMPILERS" "$@"; }

case $command in
  roots) roots "$@" ;;
  matrix) matrix "$@" ;;
  classify) caf2 classify "$1" ;;
  selftest) selftest ;;
  replay)
    selftest
    matrix pin > "$tmp/evidence"
    status=0; caf2 classify "$tmp/evidence" > "$tmp/verdicts" || status=$?
    [ "$status" -eq 1 ] || { echo "caf2: the pin has known defects, but the classifier's exit code is $status" >&2; exit 1; }
    diff <(grep '^pin' "$here/recorded/verdicts.tsv") "$tmp/verdicts"
    said=$(switched_off 2> "$tmp/log") || { cat "$tmp/log" >&2; exit 1; }
    [ "$said" = true ] || { echo "caf2: with the warning switched off in its module, issue 6990's program prints '$said'" >&2; exit 1; }
    echo "caf2: a module can switch off the warning that bars issue 6990, against -W error: false is proved, true printed" >&2
    mapfile -t wanted < "$here/core-roots.txt"
    roots "${wanted[@]}" ;;
esac
