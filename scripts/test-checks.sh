#!/usr/bin/env bash
# Self-test of the CI checks: both must reject the fixtures in AuditFixtures/,
# so that a check that silently passes everything is caught. See doc/CHECKS.md.
set -euo pipefail
cd "$(dirname "$0")/.."

fail() { echo "test-checks: $*" >&2; exit 1; }

# 1. The text check rejects every fixture file.
for f in AuditFixtures/Bad.lean; do
  if ./scripts/check-forbidden.sh "$f" >/dev/null 2>&1; then
    fail "check-forbidden.sh accepted $f"
  fi
done

# 1b. The exemption for experiment metaprograms is what lets them pass: checked directly, an
#     exempt file is rejected (it really uses `partial def`).
if ./scripts/check-forbidden.sh Experiments/Meta/LiftFun.lean >/dev/null 2>&1; then
  fail "check-forbidden.sh accepted Experiments/Meta/LiftFun.lean when named explicitly"
fi

# 2. The audit reports exactly the expected violations, and exits 1.
lake build AuditFixtures audit >/dev/null
set +e
lake exe audit --axiom-free AuditFixtures.AxiomFree AuditFixtures \
  >/dev/null 2>/tmp/audit-actual.txt
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "audit exited with $rc on the fixtures, expected 1"
diff -u AuditFixtures/expected-audit.txt /tmp/audit-actual.txt \
  || fail "audit output differs from AuditFixtures/expected-audit.txt"

# 3. Bad arguments exit 2.
set +e
lake exe audit --bogus >/dev/null 2>&1
rc=$?
set -e
[ "$rc" -eq 2 ] || fail "audit exited with $rc on a bad option, expected 2"

echo "test-checks: all checks reject their fixtures"
