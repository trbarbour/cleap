#!/usr/bin/env bash
# CB1 (doc/CHECKS.md): verdict equivalence of CI's Lake artifact store, on a four-module scratch package.
# CI's policy is modelled exactly: each run starts from a clean checkout (no .lake), restores the store,
# builds with --wfail and -o, and only when green prunes the store to the live set and keeps it.
# Checked: a fetched build gives the verdict of a cold build for an unchanged tree, a warning, a failing
# compile-time assertion, a changed imported definition and a removed module; stores of two branches merged
# by union serve both branches with nothing rebuilt. Also checked: the hazard that makes CI save only on
# green (a store kept after a failed --wfail build lets the warning pass); if Lake stops having it, this
# test says so, and the rule may be relaxed.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(pwd)
fail() { echo "test-lake-store: $*" >&2; exit 1; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pkg="$tmp/pkg"
mkdir -p "$pkg/T"
cp lean-toolchain "$pkg/"
cat > "$pkg/lakefile.toml" <<'EOF'
name = "storetest"
defaultTargets = ["T"]
restoreAllArtifacts = true

[[lean_lib]]
name = "T"
EOF
write_tree() {  # the base tree: B reads A through a compile-time test; T imports all three
  echo 'def T.A.val : Nat := 1' > "$pkg/T/A.lean"
  printf 'import T.A\ndef T.B.val : Nat := T.A.val + 1\n#guard T.A.val = 1\n' > "$pkg/T/B.lean"
  echo 'def T.C.val : Nat := 3' > "$pkg/T/C.lean"
  printf 'import T.A\nimport T.B\nimport T.C\n' > "$pkg/T.lean"
}

export LAKE_ARTIFACT_CACHE=true
# One CI run against store $1, policy $2 (green: keep the store only when green; always: keep it anyway).
# Sets VERDICT (green/red) and BUILT (modules compiled, not fetched).
ci_run() {
  local store=$1 policy=$2
  rm -rf "$pkg/.lake" "$tmp/work"
  mkdir -p "$store"
  cp -r "$store" "$tmp/work"
  set +e
  (cd "$pkg" && LAKE_CACHE_DIR="$tmp/work" lake build --wfail -o "$tmp/live.jsonl") > "$tmp/out.txt" 2>&1
  local rc=$?
  set -e
  BUILT=$(grep -c 'Built T' "$tmp/out.txt" || true)
  if [ "$rc" -eq 0 ]; then
    VERDICT=green
    python3 "$root/scripts/prune-lake-cache.py" "$tmp/work" "$tmp/live.jsonl" >/dev/null \
      || fail "the pruner refused a store a green build left"
  else
    VERDICT=red
  fi
  if [ "$VERDICT" = green ] || [ "$policy" = always ]; then
    rm -rf "$store"; mv "$tmp/work" "$store"
  fi
}
expect() {  # $1 case, $2 verdict, $3 built (or "-" for any)
  [ "$VERDICT" = "$2" ] || fail "$1: verdict $VERDICT, expected $2"
  [ "$3" = - ] || [ "$BUILT" -eq "$3" ] || fail "$1: $BUILT modules built, expected $3"
}

S="$tmp/store"
write_tree
ci_run "$S" green; expect "cold build" green 4
ci_run "$S" green; expect "unchanged tree from the store" green 0

echo 'theorem T.B.w : True := sorry' >> "$pkg/T/B.lean"
ci_run "$S" green; expect "warning, first run" red -
ci_run "$S" green; expect "warning, second run from the store" red -
write_tree

sed -i 's/#guard T.A.val = 1/#guard T.A.val = 2/' "$pkg/T/B.lean"
ci_run "$S" green; expect "failing compile-time test, first run" red -
ci_run "$S" green; expect "failing compile-time test, second run from the store" red -
write_tree

sed -i 's/:= 1/:= 5/' "$pkg/T/A.lean"
ci_run "$S" green; expect "changed imported definition breaks a dependant's test" red -
write_tree

rm "$pkg/T/C.lean"
ci_run "$S" green; expect "removed module" red -
write_tree

ci_run "$S" green; expect "unchanged tree after the failures" green 0

# Two branches, each building from a cold store; the union of their stores serves both.
S1="$tmp/s1"; S2="$tmp/s2"
write_tree; echo 'def T.A.extra : Nat := 7' >> "$pkg/T/A.lean"
ci_run "$S1" green; expect "branch one, cold" green 4
write_tree; echo 'def T.C.extra : Nat := 8' >> "$pkg/T/C.lean"
ci_run "$S2" green; expect "branch two, cold" green 4
SU="$tmp/union"; cp -r "$S1" "$SU"; cp -rn "$S2"/. "$SU"/ 2>/dev/null
write_tree; echo 'def T.A.extra : Nat := 7' >> "$pkg/T/A.lean"
ci_run "$SU" green; expect "branch one from the merged store" green 0
write_tree; echo 'def T.C.extra : Nat := 8' >> "$pkg/T/C.lean"
rm -rf "$SU"; cp -r "$S1" "$SU"; cp -rn "$S2"/. "$SU"/ 2>/dev/null   # afresh: the green run above pruned it to branch one
ci_run "$SU" green; expect "branch two from the merged store" green 0

# The hazard behind save-on-green: keep the store after a failed --wfail build, and the warning passes.
SH="$tmp/hazard"
write_tree
ci_run "$SH" always; expect "hazard: cold" green 4
echo 'theorem T.B.w : True := sorry' >> "$pkg/T/B.lean"
ci_run "$SH" always; expect "hazard: warning, first run" red -
ci_run "$SH" always
[ "$VERDICT" = green ] \
  || fail "Lake no longer passes a stored module that warned (hazard gone): CI's save-on-green rule may be relaxed; update this test"

echo "test-lake-store: cold, fetched, warning, failing test, changed import, removed module, merged stores: verdicts agree; save-on-green hazard present"
