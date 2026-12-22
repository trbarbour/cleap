# group: a
. scripts/checks-lib.sh

# 5. The audit's inventory (E4.3, C4, C6), against the built environment: a job that misses modules
#    fails, naming a generated name and its module; a job that imports a fixture fails.
set +e
out=$(lake -q exe coverage --job Cleap.Bridge.V5Client 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a job that misses modules (C4)"
grep -qF "(recorded in Cleap.Bridge.V7Client) is checked by no audit job" <<<"$out" \
  || fail "coverage did not name a missing generated name of Cleap.Bridge.V7Client (C4)"
set +e
out=$(lake -q exe coverage --job CleapTests 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a job that imports a fixture (C6)"
grep -qF "C6: the audit job CleapTests imports the fixture Cleap.Tests.AuditSelfTest" <<<"$out" \
  || fail "coverage did not name the fixture in the job (C6)"
