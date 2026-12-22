# group: a
. scripts/checks-lib.sh

# CB1 (doc/CHECKS.md): the Lake store pruner keeps exactly the live set, each kept mapping agreeing with the
# live file; a second run changes nothing; every refusal leaves the store unchanged.
tmp=$(mktemp -d)
cb_store() {  # a store with a module, an object file, an executable and one dead entry
  rm -rf "$tmp/s"; mkdir -p "$tmp/s/outputs/KicsLean" "$tmp/s/artifacts"
  for a in m.olean m.ilean m.c x.o exe old.olean; do echo "$a" > "$tmp/s/artifacts/$a"; done
  echo '{"o":["m.olean"],"i":"m.ilean","c":"m.c"}' > "$tmp/s/outputs/KicsLean/mmmm.json"
  echo '"x.o"' > "$tmp/s/outputs/KicsLean/xxxx.json"
  echo '"exe"' > "$tmp/s/outputs/KicsLean/eeee.json"
  echo '{"o":["old.olean"],"i":"m.ilean","c":"m.c"}' > "$tmp/s/outputs/KicsLean/dead.json"
}
cb_listing() { (cd "$tmp/s" && find . -type f | sort | xargs cat | sha256sum; find . -type f | sort); }
cb_live() { { echo '"2025-09-10"'; printf '%s\n' "$@"; } > "$tmp/live.jsonl"; }
cb_good=('["mmmm",{"o":["m.olean"],"i":"m.ilean","c":"m.c"}]' '["xxxx","x.o"]' '["eeee","exe"]')
cb_store; cb_live "${cb_good[@]}" "${cb_good[0]}"   # an identical repeated entry is allowed
python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null || fail "CB1: the pruner failed on a good store"
[ "$(ls "$tmp/s/artifacts" | tr '\n' ' ')" = "exe m.c m.ilean m.olean x.o " ] \
  || fail "CB1: the pruner kept the wrong artifacts: $(ls "$tmp/s/artifacts" | tr '\n' ' ')"
[ "$(ls "$tmp/s/outputs/KicsLean" | tr '\n' ' ')" = "eeee.json mmmm.json xxxx.json " ] \
  || fail "CB1: the pruner kept the wrong mappings"
before=$(cb_listing)
out=$(python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl") || fail "CB1: a second prune failed"
grep -qF "dropped 0 mappings and 0 artifacts" <<<"$out" || fail "CB1: a second prune dropped something: $out"
[ "$(cb_listing)" = "$before" ] || fail "CB1: a second prune changed the store"
cb_refuses() {  # $1: what; the rest: live entries. The prune must exit 1 and leave the store as it was.
  local what=$1; shift
  cb_store; [ -n "${CB_EXTRA:-}" ] && eval "$CB_EXTRA"
  cb_live "$@"; local before; before=$(cb_listing)
  set +e; python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null 2>&1; local rc=$?; set -e
  [ "$rc" -eq 1 ] || fail "CB1: the pruner accepted $what (exit $rc)"
  [ "$(cb_listing)" = "$before" ] || fail "CB1: the pruner changed the store although it refused $what"
}
cb_refuses "a live file with no mappings"
cb_refuses "a mapping whose stored outputs differ from the live file's" '["mmmm",{"o":["old.olean"],"i":"m.ilean","c":"m.c"}]'
cb_refuses "a live entry naming a different artifact than the store" '["xxxx","exe"]'
cb_refuses "null outputs" '["xxxx",null]'
cb_refuses "an input listed twice with different outputs" '["xxxx","x.o"]' '["xxxx","exe"]'
cb_refuses "a live mapping missing from the store" '["nnnn","x.o"]'
cb_refuses "a path in place of a file name" '["xxxx","../x.o"]'
cb_refuses "module outputs with an unknown key" '["mmmm",{"o":["m.olean"],"i":"m.ilean","c":"m.c","z":"x.o"}]'
cb_refuses "module outputs with an empty olean list" '["mmmm",{"o":[],"i":"m.ilean","c":"m.c"}]'
# Empty outputs: Lake 4.25 writes none (a module always has an olean, ilean and C file; any other target one
# artifact), so each empty shape is refused (I6 C4).
cb_refuses "an empty file name as outputs" '["xxxx",""]'
cb_refuses "an empty object as outputs" '["mmmm",{}]'
cb_refuses "an empty list as outputs" '["xxxx",[]]'
cb_refuses "module outputs missing their C file" '["mmmm",{"o":["m.olean"],"i":"m.ilean"}]'
CB_EXTRA='rm "$tmp/s/artifacts/x.o"' cb_refuses "a live artifact missing from the store" "${cb_good[@]}"
CB_EXTRA='mkdir -p "$tmp/s/outputs/Other"' cb_refuses "a store with two scopes" "${cb_good[@]}"
cb_store; { echo '"1999-01-01"'; printf '%s\n' "${cb_good[@]}"; } > "$tmp/live.jsonl"
set +e; python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null 2>&1; rc=$?; set -e
[ "$rc" -eq 1 ] || fail "CB1: the pruner accepted a live file of another schema version"
rm -rf "$tmp"
