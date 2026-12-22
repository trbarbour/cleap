# group: c
. scripts/checks-lib.sh

# Step I10 T5 (doc/TASK-I10.md K7, CM1): the split memo comparison. scripts/audit-full.lean carries its self-test as
# #guard lines (a root left out of the division, one in two parts, a part missing, a wrong memo found in either order
# at every number of parts), run here without the comparison itself. Then the cover check on the real roots refuses a
# directory with no part.
MEMO_SELF_TEST=1 lake -q env lean scripts/audit-full.lean >/dev/null || fail "scripts/audit-full.lean: its self-test failed (I10 T5)"
tmp=$(mktemp -d)
set +e
out=$(MEMO_COVER="$tmp" lake -q env lean scripts/audit-full.lean 2>&1)
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "the cover check accepted no part at all (I10 T5)"
grep -qF "is compared 0 times, expected" <<<"$out" || fail "the cover check did not name a root left out (I10 T5): $out"
rm -rf "$tmp"
