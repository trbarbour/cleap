#!/usr/bin/env bash
# Step V35: the order of imports. `Inst` makes an instance for lists that runs a choice's alternative twice, for whoever
# imports it. `Hiding` has other declarations under the units' names, in a namespace. Modules import these and the units
# in both orders and ask for the whole matrix, from the root and in the namespace, and after a first question that fails
# at a low limit. Every answer has to be the recorded one (`V35Record.agrees`). Everything is compiled in a directory of
# its own, which is removed. Run it from the repository's root after `lake build`.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

cat > "$dir/Inst.lean" <<'EOF'
import Cleap.Bridge.V20Filter
@[reducible, instance 100000] def Inst.again {α : Type} : KicsLean.NonDet (_root_.List.L α) where
  choice i ars alts := .choice i ars fun j => let _r := alts j; alts j
  fail := .fail
  hole := .hole
  guard := .guard
  cut := .cut
EOF
cat > "$dir/Hiding.lean" <<'EOF'
import Cleap.Bridge.V20Filter
namespace Hiding
def Cleap.Bridge.V35Unit.honest.G : Nat := 0
def Cleap.Bridge.V23Rec.Obl : Nat := 0
end Hiding
EOF

path=$(lake env printenv LEAN_PATH):$dir
for m in Inst Hiding; do LEAN_PATH=$path lean -R "$dir" -o "$dir/$m.olean" "$dir/$m.lean"; done
units=Cleap.Bridge.V35Record
ask() { # whether there is the other instance, the namespace or "", whether to fail first, then the imports in order
  local inst=$1 ns=$2 fail=$3 names=false; shift 3
  if [ -n "$ns" ]; then names=true; fi
  { printf 'import %s\n' "$@"
    if [ -n "$ns" ]; then echo "namespace $ns"; fi
    if [ "$fail" = yes ]; then
      echo "#eval Cleap.Bridge.V35Reads.failing"
    fi
    echo "#eval Cleap.Bridge.V35Record.agrees $names $inst"
  } > "$dir/Ask.lean"
  LEAN_PATH=$path lean -R "$dir" "$dir/Ask.lean"
  echo "as recorded: imports $*; namespace ${ns:-none}; a failure first: $fail"
}
for fail in no yes; do
  ask false "" $fail "$units"
  ask true "" $fail "$units" Inst
  ask true "" $fail Inst "$units"
  ask false Hiding $fail "$units" Hiding
  ask false Hiding $fail Hiding "$units"
  ask true Hiding $fail "$units" Hiding Inst
  ask true Hiding $fail Inst Hiding "$units"
done
