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

# Step I16: stores that Lake 4.25.0, 4.36.0 and 4.37.1 made (scripts/fixtures/lake-store), each read by its own format's
# reader. Kept: every file but the packed ones, an object file and an executable among them. Each fault is refused with
# its own message, and the store is left as it was.
lf_store() {  # $1 the version: its store in $tmp/s, its live list in $tmp/live.jsonl
  rm -rf "$tmp/s"; mkdir -p "$tmp/s/artifacts"
  cp -r "scripts/fixtures/lake-store/$1/outputs" "$tmp/s/outputs"
  cp "scripts/fixtures/lake-store/$1/live.jsonl" "$tmp/live.jsonl"
  local a; while read -r a; do echo "$a" > "$tmp/s/artifacts/$a"; done < "scripts/fixtures/lake-store/$1/artifacts.txt"
}
lf_refuses() {  # $1 the version, $2 what, $3 part of the message, $4 the damage (a command)
  lf_store "$1"; eval "$4"; local before out rc; before=$(cb_listing)
  set +e; out=$(python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" 2>&1); rc=$?; set -e
  [ "$rc" -eq 1 ] || fail "CB1: the pruner accepted $2 in a store of Lean $1 (exit $rc)"
  grep -qF -- "$3" <<<"$out" || fail "CB1: Lean $1, $2: no '$3' in: $out"
  [ "$(cb_listing)" = "$before" ] || fail "CB1: Lean $1: the pruner changed the store although it refused $2"
}
for v in 4.25.0 4.36.0 4.37.1; do
  lf_store "$v"
  # Leftovers of another toolchain, in the other format and in none: dropped unread.
  echo '{"o":["old.olean"],"i":"old.ilean","c":"old.c"}' > "$tmp/s/outputs/storetest/dead.json"
  echo '{"schemaVersion":"2026-02-25","service":null,"data":"old.o"}' > "$tmp/s/outputs/storetest/dead2.json"
  echo '{' > "$tmp/s/outputs/storetest/dead3.json"; touch "$tmp/s/artifacts/old.olean" "$tmp/s/artifacts/old.o"
  python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null || fail "CB1: the pruner refused a store of Lean $v"
  cmp -s <(ls "$tmp/s/artifacts" | LC_ALL=C sort) <(grep -v '\.ltar$' "scripts/fixtures/lake-store/$v/artifacts.txt" | LC_ALL=C sort) \
    || fail "CB1: Lean $v: the pruner kept the wrong artifacts"
  diff -r "$tmp/s/outputs" "scripts/fixtures/lake-store/$v/outputs" >/dev/null || fail "CB1: Lean $v: the pruner kept the wrong records"
  [ -n "$(ls "$tmp/s/artifacts" | grep '\.o$')" ] && [ -n "$(ls "$tmp/s/artifacts" | grep -v '\.')" ] \
    || fail "CB1: the fixture of Lean $v has no object file or no executable"
  out=$(python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl") || fail "CB1: Lean $v: a second prune failed"
  grep -qF "dropped 0 mappings and 0 artifacts" <<<"$out" || fail "CB1: Lean $v: a second prune dropped something: $out"

  lf_refuses "$v" "a missing file" "artifacts of live mappings are not in the store" 'rm "$(ls "$tmp"/s/artifacts/*.olean | head -1)"'
  lf_refuses "$v" "a missing record" "live mapping" 'rm "$(ls "$tmp"/s/outputs/storetest/*.json | head -1)"'
  lf_refuses "$v" "an unknown version mark" "a live list with the version mark '1999-01-01'" \
    'sed -i "1s/.*/\"1999-01-01\"/" "$tmp/live.jsonl"'
  lf_refuses "$v" "a live list cut short" "not JSON (cut short?)" 'truncate -s -5 "$tmp/live.jsonl"'
  lf_refuses "$v" "a record cut short" "not JSON (cut short?)" \
    'truncate -s -5 "$(grep -l ilean "$tmp"/s/outputs/storetest/*.json | head -1)"'
  # The mark alone chooses the reader: a store under the other format's mark is refused.
  other=2025-09-10; told="module outputs with keys"
  [ "$v" != 4.25.0 ] || { other=2026-03-17; told="is not a file name"; }
  lf_refuses "$v" "the other format's mark" "$told" 'sed -i "1s/.*/\"$other\"/" "$tmp/live.jsonl"'
done
for v in 4.36.0 4.37.1; do
  one='$(grep -l ilean "$tmp"/s/outputs/storetest/*.json | head -1)'
  lf_refuses "$v" "a record's unknown version mark" "a record with the version mark '1999-01-01'" "sed -i s/2026-02-25/1999-01-01/ \"$one\""
  lf_refuses "$v" "a record of the old format" "a record with the version mark None" "echo '{\"o\":[\"a\"],\"i\":\"b\",\"c\":\"c\"}' > \"$one\""
  lf_refuses "$v" "a record from a cache service" "a record from a cache service" "sed -i 's/\"service\": *null/\"service\":\"s\"/' \"$one\""
  lf_refuses "$v" "a module without its Boolean" "module outputs with keys" "sed -i 's/\"m\": *[a-z]*,//' \"$one\""
  lf_refuses "$v" "an object file under another name" "differ from the live file's" \
    'sed -i "s/\"[0-9a-f]*\.o\"/\"0.o\"/" "$tmp/live.jsonl"'
  # A packed file that a live record names is part of the build's outputs, so it stays.
  lf_store "$v"; ltar=$(cd "$tmp/s/artifacts"; ls *.ltar | head -1)
  sed -i "s/\"m\":/\"l\":\"$ltar\",\"m\":/" "$(grep -l ilean "$tmp"/s/outputs/storetest/*.json | head -1)"
  python3 scripts/prune-lake-cache.py "$tmp/s" "$tmp/live.jsonl" >/dev/null || fail "CB1: Lean $v: refused a record that names its packed file"
  [ "$(cd "$tmp/s/artifacts"; ls *.ltar)" = "$ltar" ] || fail "CB1: Lean $v: the packed file that a record names was dropped"
done
rm -rf "$tmp"
