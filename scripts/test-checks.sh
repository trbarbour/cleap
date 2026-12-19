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

if ./scripts/check-forbidden.sh Cleap/Meta/Lift.lean >/dev/null 2>&1; then
  fail "check-forbidden.sh accepted Cleap/Meta/Lift.lean when named explicitly"
fi

# 1b'. The development rule of TASK-A1 (V6) rejects each of the five classical forms in code,
#      and ignores them in comments.
set +e
./scripts/check-classical.sh AuditFixtures/ClassicalText.lean >/dev/null 2>/tmp/classical-out.txt
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "check-classical.sh accepted AuditFixtures/ClassicalText.lean"
n=$(grep -c '^AuditFixtures/ClassicalText.lean:' /tmp/classical-out.txt || true)
[ "$n" -eq 5 ] || fail "check-classical.sh reported $n of the 5 classical uses in the fixture"
./scripts/check-classical.sh AuditFixtures/ClassicalComments.lean >/dev/null \
  || fail "check-classical.sh rejected classical principles named only in comments"

# 1c. The import-only compatibility check (S3, doc/TASK-3y.md) rejects modules that differ.
tmp=$(mktemp -d)
cp -r scripts CleapCompat "$tmp"/
echo "def extra := 0" >> "$tmp/CleapCompat/Without.lean"
if (cd "$tmp" && ./scripts/check-compat.sh >/dev/null 2>&1); then
  fail "check-compat.sh accepted modules that differ"
fi
rm -rf "$tmp"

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

# 2b. Rule R9 against the self-test's exception list (TASK-A1, V4): a theorem needing
#     Classical.choice through a listed root but not itself listed fails, an unknown name on
#     the list fails, and a stale entry gives a warning. Exit code 1.
set +e
lake exe audit --self-test-exceptions --axiom-free AuditFixtures.AxiomFree AuditFixtures \
  >/tmp/audit-exc-out.txt 2>&1
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "audit exited with $rc on the self-test exception list, expected 1"
grep '^R9' /tmp/audit-exc-out.txt | diff -u AuditFixtures/expected-exceptions.txt - \
  || fail "R9 output differs from AuditFixtures/expected-exceptions.txt"

# 3. Bad arguments exit 2.
set +e
lake exe audit --bogus >/dev/null 2>&1
rc=$?
set -e
[ "$rc" -eq 2 ] || fail "audit exited with $rc on a bad option, expected 2"

echo "test-checks: all checks reject their fixtures"
./scripts/check-source-deps.sh --self-test  # D1, D2 of doc/TASK-S1.md (CS1)
./scripts/check-owner-imports.sh --self-test  # O8 of doc/TASK-B7.md (CO1)
python3 scripts/gen-e3-company.py --check  # C4 of doc/TASK-E3.md: the company modules match the clients
