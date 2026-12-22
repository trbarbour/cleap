# group: b
. scripts/checks-lib.sh

# 2. The audit reports exactly the expected violations, and exits 1.
lake build AuditFixtures audit >/dev/null
set +e
lake -q exe audit --axiom-free AuditFixtures.AxiomFree AuditFixtures \
  >/dev/null 2>/tmp/audit-actual.txt
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "audit exited with $rc on the fixtures, expected 1"
diff -u AuditFixtures/expected-audit.txt /tmp/audit-actual.txt \
  || fail "audit output differs from AuditFixtures/expected-audit.txt"

# 2b. Rule R9 against the self-test's exception list (TASK-A1, V4): a theorem needing
#     Classical.choice through a listed root but not itself listed fails, an unknown name on
#     the list fails, and a stale entry gives a warning. Exit code 1.
set +e
lake -q exe audit --self-test-exceptions --axiom-free AuditFixtures.AxiomFree AuditFixtures \
  >/tmp/audit-exc-out.txt 2>&1
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "audit exited with $rc on the self-test exception list, expected 1"
grep '^R9' /tmp/audit-exc-out.txt | diff -u AuditFixtures/expected-exceptions.txt - \
  || fail "R9 output differs from AuditFixtures/expected-exceptions.txt"

# 3. Bad arguments exit 2.
set +e
lake -q exe audit --bogus >/dev/null 2>&1
rc=$?
set -e
[ "$rc" -eq 2 ] || fail "audit exited with $rc on a bad option, expected 2"
