# group: b
. scripts/checks-lib.sh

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
#      A module named by a step's own list (scripts/classical-free/) is checked as the others are, and a list that
#      can't be read, or names no module, fails (step I11).
lists=$(mktemp -d)
if CLASSICAL_LISTS=$lists ./scripts/check-classical.sh >/dev/null 2>&1; then
  fail "check-classical.sh passed without a list to read"
fi
printf '# a step\nAuditFixtures/ClassicalText.lean  # why\n' > "$lists/X1.txt"
if CLASSICAL_LISTS=$lists ./scripts/check-classical.sh >/dev/null 2>"$lists/out"; then
  fail "check-classical.sh accepted a module of a step's list that uses classical principles"
fi
grep -q '^AuditFixtures/ClassicalText.lean:' "$lists/out" || fail "check-classical.sh did not name the listed module"
rm -r "$lists"

# 1b''. Step G10.4 (Y7, CG1): the guard-order check rejects PR 273's shape and accepts the tree.
if ./scripts/check-guard-order.sh scripts/fixtures/guard-order-bad/Bad.lean >/dev/null 2>&1; then
  fail "check-guard-order.sh accepted scripts/fixtures/guard-order-bad/Bad.lean"
fi
./scripts/check-guard-order.sh >/dev/null || fail "check-guard-order.sh rejected the tree"
