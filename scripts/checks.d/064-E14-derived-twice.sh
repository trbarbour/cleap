# group: b
. scripts/checks-lib.sh
# E14 T1 (doc/TASK-E14.md S1): a third module that derives the claims B7's two tests derive on purpose.
set +e
out=$(lake -q exe coverage --expect Cleap.Tests.E14ThirdB7Joint 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a third derivation of B7's claims (E14 T1)"
grep -qF 'E14: `Cleap.Bridge.B7Base.b7q.certified` is derived in [Cleap.Bridge.B7Names, Cleap.Bridge.B7NamesOne, Cleap.Tests.E14ThirdB7], but the exception lists [Cleap.Bridge.B7Names, Cleap.Bridge.B7NamesOne] only' <<<"$out" \
  || fail "coverage did not name the third deriving module (E14 T1): $out"
