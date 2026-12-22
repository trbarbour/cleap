# group: c
. scripts/checks-lib.sh

# E13 T2 (doc/TASK-E13.md S3): the whole-tree check refuses competing providers of a derived lemma,
# with the same message in both import orders (the fixtures run `#provider_check` themselves too).
for m in Cleap.Tests.E13JointAB Cleap.Tests.E13JointBA; do
  set +e
  out=$(lake -q exe coverage --expect "$m" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "coverage accepted competing providers in $m (E13 T2)"
  grep -qF 'E13: `Cleap.Tests.E13Base.tw.toRef_rec` has more than one provider: registered in [Cleap.Tests.E13ProvA], derived in [Cleap.Tests.E13ProvA, Cleap.Tests.E13SibB]' <<<"$out" \
    || fail "coverage did not name both providers in $m (E13 T2): $out"
done
