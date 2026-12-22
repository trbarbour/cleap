# group: b
. scripts/checks-lib.sh

# E11 T1, T2 (doc/TASK-E11.md D4): the number lift is owned; a runtime-class and a competing
# bridge-class instance on `N.L` outside the owner are refused, alone and in a client that imports the
# owner's bridge part, in both import orders.
for m in Cleap.Tests.E11RogueNumber Cleap.Tests.E11ClientAB Cleap.Tests.E11ClientBA; do
  set +e
  out=$(lake -q exe coverage --owner-scan "$m" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "the owner scan accepted instances on N.L outside its owner in $m (E11 T1, T2)"
  grep -qF "rogueHoleN" <<<"$out" || fail "the owner scan did not name the competing number instance in $m (E11 T2): $out"
  grep -qF "rogueEmbed" <<<"$out" || fail "the owner scan did not name the runtime instance on N.L in $m (E11 T1): $out"
done
