# group: c
. scripts/checks-lib.sh

# 8. Step E7 (doc/TASK-E7.md T2): the ordinary jobs allow no count-gate bypass. The fixture with the
#    three deliberate bypasses, put where the ordinary jobs are held to it: coverage fails, naming each
#    (whatever any pin says). Its own run of the gate audit reports them (pinned in the fixture).
set +e
out=$(lake -q exe coverage --expect Cleap.Tests.E7GateBypass 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage with the ordinary jobs accepted a count-gate bypass (E7 T2)"
for b in bypassFixture consumeFixture transportFixture; do
  grep -qF "E7: \`Cleap.Tests.E7GateBypass.$b\` (in Cleap.Tests.E7GateBypass) uses the count gate without \`count_gate\`; the ordinary audit jobs allow no bypass" <<<"$out" \
    || fail "coverage did not name the bypass $b under the ordinary jobs (E7 T2): $out"
done
