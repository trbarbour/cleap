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
# CB4: at every green run of this file, Lake's trace files give the live set of -o (scripts/lake_live.py, as CI calls it).
trace_begin() { rm -f "$tmp/token"; python3 "$root/scripts/lake_live.py" begin "$tmp/token" --build "$pkg/.lake/build" || fail "CB4: begin"; }
trace_same() {
  local out; out=$(python3 "$root/scripts/lake_live.py" compare "$tmp/token" "$tmp/work" --build "$pkg/.lake/build")
  grep -q '^live-sets: {"outcome": "same"' <<<"$out" || fail "CB4: the live sets differ: $out"
}
# One CI run against store $1, policy $2 (green: keep the store only when green; always: keep it anyway).
# Sets VERDICT (green/red) and BUILT (modules compiled, not fetched).
ci_run() {
  local store=$1 policy=$2
  rm -rf "$pkg/.lake" "$tmp/work"
  mkdir -p "$store"
  cp -r "$store" "$tmp/work"
  trace_begin
  set +e
  (cd "$pkg" && LAKE_CACHE_DIR="$tmp/work" lake build --wfail -o "$tmp/live.jsonl") > "$tmp/out.txt" 2>&1
  local rc=$?
  set -e
  BUILT=$(grep -c 'Built T' "$tmp/out.txt" || true)
  if [ "$rc" -eq 0 ]; then
    VERDICT=green
    python3 "$root/scripts/prune-lake-cache.py" "$tmp/work" "$tmp/live.jsonl" >/dev/null \
      || fail "the pruner refused a store a green build left"
    trace_same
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

# I46: a pull request keeps only what its base's store lacks (scripts/own_store.py, as ci.yml calls it). Its next run, on a
# newer base, starts from that base's store and its own files, and compiles only what neither has.
own() { python3 "$root/scripts/own_store.py" "$@" >/dev/null || fail "own_store: $*"; }
write_tree; SB="$tmp/base1"; ci_run "$SB" green; expect "the base, cold" green 4
SP="$tmp/pr"; cp -r "$SB" "$SP"; own lay "$tmp/own" "$SP" "$tmp/base-files"
echo 'def T.A.extra : Nat := 7' >> "$pkg/T/A.lean"
ci_run "$SP" green; expect "a PR on its base's store" green 3          # A, B and T; C comes from the base
own take "$SP" "$tmp/base-files" "$tmp/own"
[ "$(du -s "$tmp/own" | cut -f1)" -lt "$(du -s "$SP" | cut -f1)" ] || fail "the PR's own store isn't smaller than the whole"
rm -rf "$SP"; cp -r "$SB" "$SP"; own lay "$tmp/own" "$SP" "$tmp/base-files"
ci_run "$SP" green; expect "the PR again, from the base's store and its own" green 0
write_tree; echo 'def T.C.extra : Nat := 8' >> "$pkg/T/C.lean"
SB2="$tmp/base2"; cp -r "$SB" "$SB2"; ci_run "$SB2" green; expect "the next base" green 2
echo 'def T.A.extra : Nat := 7' >> "$pkg/T/A.lean"
rm -rf "$SP"; cp -r "$SB2" "$SP"; own lay "$tmp/own" "$SP" "$tmp/base-files"
ci_run "$SP" green; expect "the PR on the next base" green 1           # only T, which imports both changes
write_tree

# CB2 (I7.3, K9): the store travels as an artifact, a zstd tarball of the pruned store. A run that restores it
# into an empty store gets a cold build's verdict, in each case above that a published store can meet. Only a
# green build publishes (the build job publishes after its --wfail build passed).
publish() {  # $1 store, $2 artifact file: pack as ci.yml does
  tar --zstd -cf "$2" -C "$1" .
}
from_artifact() {  # $1 artifact file, $2 store to create: unpack as ci.yml does
  rm -rf "$2"; mkdir -p "$2"; tar --zstd -xf "$1" -C "$2"
}
SA="$tmp/art-src"; A="$tmp/store.tar.zst"
write_tree
ci_run "$SA" green; expect "artifact: the landing run, cold" green 4
publish "$SA" "$A"
from_artifact "$A" "$tmp/sa1"; ci_run "$tmp/sa1" green; expect "artifact: the same tree (main's run, a check job)" green 0
echo 'theorem T.B.w : True := sorry' >> "$pkg/T/B.lean"
from_artifact "$A" "$tmp/sa2"; ci_run "$tmp/sa2" green; expect "artifact: a warning in the next change" red -
write_tree
sed -i 's/#guard T.A.val = 1/#guard T.A.val = 2/' "$pkg/T/B.lean"
from_artifact "$A" "$tmp/sa3"; ci_run "$tmp/sa3" green; expect "artifact: a failing compile-time test" red -
write_tree
sed -i 's/:= 1/:= 5/' "$pkg/T/A.lean"
from_artifact "$A" "$tmp/sa4"; ci_run "$tmp/sa4" green; expect "artifact: a changed imported definition" red -
write_tree
echo 'def T.C.extra : Nat := 8' >> "$pkg/T/C.lean"
from_artifact "$A" "$tmp/sa5"; ci_run "$tmp/sa5" green; expect "artifact: the next change builds only its own module and the root" green 2
write_tree

# CB3 (I12 L5): an early build's store arrives while the ordinary build runs, with Lake itself: the build is killed at
# its slow module, and the run goes on from the early store. The verdict is that of an ordinary build in every case.
race_run() {  # $1 the early store to deliver; sets VERDICT, BUILT (by the second build) and TOLD
  rm -rf "$pkg/.lake" "$tmp/work" "$tmp/early"
  mkdir -p "$tmp/early/unpacking"
  trace_begin
  cp -r "$1/." "$tmp/early/unpacking/"
  ( for _ in $(seq 600); do [ -e "$tmp/slow-began" ] && break; sleep 0.1; done
    mv "$tmp/early/unpacking" "$tmp/early/store" ) &
  rm -f "$tmp/slow-began"
  set +e
  (cd "$pkg" && python3 "$root/scripts/early_build.py" race --early "$tmp/early" --store "$tmp/work" -- \
     lake build --wfail -o "$tmp/live.jsonl") > "$tmp/out.txt" 2>&1
  local rc=$?
  set -e
  wait
  TOLD=$(sed -n 's/^early-build: .*"outcome": "\([a-z]*\)".*/\1/p' "$tmp/out.txt")
  BUILT=$(sed -n 's/^early-build: .*"built_second": \([0-9]*\).*/\1/p' "$tmp/out.txt")
  if [ "$rc" -eq 0 ]; then VERDICT=green; else VERDICT=red; fi
}
slow() {  # T.C takes long when it is compiled where no early build made it
  printf '#eval do\n  IO.FS.writeFile "%s" ""\n  unless (← System.FilePath.pathExists "%s") do IO.sleep 60000\n' \
    "$tmp/slow-began" "$tmp/fast" > "$pkg/T/C.lean"
  echo 'def T.C.val : Nat := 3' >> "$pkg/T/C.lean"
}
write_tree; slow; touch "$tmp/fast"
SE="$tmp/early-src"
ci_run "$SE" green; expect "race: the early build" green 4
rm "$tmp/fast"
race_run "$SE"; expect "race: the early store wins" green 0
[ "$TOLD" = used ] || fail "race: told $TOLD, expected used"
[ -s "$tmp/live.jsonl" ] && python3 scripts/prune-lake-cache.py "$tmp/work" "$tmp/live.jsonl" >/dev/null \
  || fail "race: the store that is left can't be pruned to the last build's live set"
trace_same
# What the job then saves and publishes is what an ordinary build of this tree would: the same live set.
touch "$tmp/fast"; rm -rf "$pkg/.lake"
(cd "$pkg" && LAKE_CACHE_DIR="$tmp/work" lake build --wfail -o "$tmp/live2.jsonl") >/dev/null 2>&1 || fail "race: the store left"
cmp -s <(sort "$tmp/live.jsonl") <(sort "$tmp/live2.jsonl") || fail "race: another live set than an ordinary build's"
rm "$tmp/fast"
# An early store that isn't this tree's (the rule would refuse it) can't change a verdict: Lake compiles what it lacks.
sed -i 's/#guard T.A.val = 1/#guard T.A.val = 2/' "$pkg/T/B.lean"
sed -i '/unless/d' "$pkg/T/C.lean"; sed -i 's/#guard/#eval IO.sleep 5000\n#guard/' "$pkg/T/B.lean"
race_run "$SE"; expect "race: a store of another tree, and a failing test" red -
[ "$TOLD" = used ] || fail "race: told $TOLD, expected used"
write_tree

# Step I16: a module of the module system, an object file and an executable. After the prune a build from the store builds
# nothing at all, and the executable that it restores runs.
write_tree
cp "$pkg/lakefile.toml" "$tmp/lakefile.toml"
cat >> "$pkg/lakefile.toml" <<'EOF'

[[lean_exe]]
name = "tool"
root = "Tool"
supportInterpreter = true
EOF
sed -i 's/^defaultTargets.*/defaultTargets = ["T", "tool"]/' "$pkg/lakefile.toml"
printf 'module\npublic def T.C.val : Nat := 3\n' > "$pkg/T/C.lean"
printf 'import T\ndef main : IO Unit := IO.println (T.A.val + T.C.val)\n' > "$pkg/Tool.lean"
SX="$tmp/exe"
ci_run "$SX" green; expect "executable: cold" green -
ls "$SX"/artifacts/*.o >/dev/null 2>&1 || fail "executable: the pruned store has no object file"
[ -n "$(ls "$SX/artifacts" | grep -v '\.')" ] || fail "executable: the pruned store has no executable"
[ -z "$(ls "$SX/artifacts" | grep '\.ltar$')" ] || fail "executable: the pruned store has a packed file"
ci_run "$SX" green; expect "executable: from the store" green 0
grep -q 'Built ' "$tmp/out.txt" && fail "executable: something was built again: $(grep 'Built ' "$tmp/out.txt")"
[ "$("$pkg/.lake/build/bin/tool")" = 4 ] || fail "executable: the restored one does not print 4"
rm "$pkg/Tool.lean"; cp "$tmp/lakefile.toml" "$pkg/lakefile.toml"
write_tree

# CB4, stage 2: scripts/prune-store.sh as both workflows call it. Built without -o, the store is the very one that -o gives;
# a store that lacks a module is refused, though the build directory shows nothing amiss, and so is a stale directory.
write_tree
printf '.lake\nlake-manifest.json\n' > "$pkg/.gitignore"
git -C "$pkg" init -q; git -C "$pkg" add -A; git -C "$pkg" -c user.name=t -c user.email=t@t commit -qm t
way() {  # $1 the way, $2 a command run between build and pruning; leaves the store in $tmp/work. Prints the output
  rm -rf "$pkg/.lake" "$tmp/work"; mkdir -p "$tmp/work/outputs"; trace_begin
  local evidence="$tmp/token" record=()
  [ "$1" = traces ] || { evidence="$tmp/live.jsonl"; record=(-o "$tmp/live.jsonl"); }
  (cd "$pkg" && export LAKE_CACHE_DIR="$tmp/work" && lake build --wfail "${record[@]}" >/dev/null 2>&1 && eval "$2" \
     && touch "$tmp/pruned-after" && "$root/scripts/prune-store.sh" "$1" "$tmp/work" "$evidence" 2>&1)
}
store_digest() { python3 "$root/scripts/lake_live.py" digest "$tmp/work"; }
way recording true >/dev/null || fail "prune-store: recording"
recorded=$(store_digest)
out=$(way traces true) || fail "prune-store: traces: $out"
grep -q 'needs no compilation' <<<"$out" || fail "prune-store: traces didn't try the store: $out"
[ "$(store_digest)" = "$recorded" ] || fail "prune-store: the two ways leave different stores"
[ -z "$(find "$tmp/work" -type f -newer "$tmp/pruned-after")" ] || fail "prune-store: trying the store wrote to it (ci.yml's save rule)"
[ "$(git -C "$pkg" worktree list | wc -l)" -eq 1 ] || fail "prune-store: left a worktree"
out=$(way traces 'rm .lake/build/lib/lean/T/A.* .lake/build/ir/T/A.*') && fail "prune-store: published a store without T.A"
grep -q "can't be served" <<<"$out" || fail "prune-store: refused a short store for another reason: $out"
out=$(way traces 'rm .lake/build/lib/lean/T/A.trace') && fail "prune-store: accepted an output without its trace"
grep -q 'outputs have no trace' <<<"$out" || fail "prune-store: another reason: $out"
out=$(way traces "rm '$tmp/token'") && fail "prune-store: accepted a build directory without evidence"
set +e; ./scripts/prune-store.sh other "$tmp/work" "$tmp/token" >/dev/null 2>&1; rc=$?; set -e
[ "$rc" -eq 2 ] || fail "prune-store: an unknown way gave $rc"
rm -rf "$pkg/.git" "$pkg/.gitignore"

# The hazard behind save-on-green: keep the store after a failed --wfail build, and the warning passes.
SH="$tmp/hazard"
write_tree
ci_run "$SH" always; expect "hazard: cold" green 4
echo 'theorem T.B.w : True := sorry' >> "$pkg/T/B.lean"
ci_run "$SH" always; expect "hazard: warning, first run" red -
ci_run "$SH" always
[ "$VERDICT" = green ] \
  || fail "Lake no longer passes a stored module that warned (hazard gone): CI's save-on-green rule may be relaxed; update this test"

echo "test-lake-store: cold, fetched, warning, failing test, changed import, removed module, merged stores, a store restored from an artifact, a race with an early build, an executable: verdicts agree; Lake's trace files give the live set of -o at each; save-on-green hazard present"
