#!/usr/bin/env bash
# The study of `Nat.strongRecOn` (doc/TASK-CONSTRUCTIVE-RECURSION.md): from the pinned toolchains to the verdicts.
#
#   run.sh small TOOLCHAINS OUT              the proofs, the controls on 4.37.1 and 4.38.0-rc2, what converts (minutes)
#   run.sh core TOOLCHAINS OUT SECONDS       Lean's library compiled again with the change; goes on where it stopped
#   run.sh trees TOOLCHAINS OUT              CLeaP on the release and on that library
#   run.sh judge TOOLCHAINS OUT BASELINE     both arms, and the release as it is, against the 4.36.0 build in BASELINE
#   run.sh next TOOLCHAINS OUT               the frozen proofs of 4.38.0-rc2, what builds there, in its own kernel
#   run.sh outside TOOLCHAINS OUT            the freed declarations, given to two checkers that aren't Lean's kernel
#
# TOOLCHAINS is what `scripts/constructive-replay/setup.sh DIR` makes: the three versions, by SHA-256. BASELINE is a
# checkout of `scripts/conservativity/revision`, built with its own toolchain: `lake build`, and then
# `lake build AuditFixtures`, which isn't a default target. Everything is written to OUT; the
# checkout and the production build aren't touched. `core` needs `small` before it, `trees` needs `core`, and
# `judge` needs `trees`, and `outside` and `next` need `judge`. About 9 GB in all.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; repo="$(cd "$here/../.." && pwd)"
[ $# -ge 3 ] || { sed -n '2,17p' "$0" | cut -c3-; exit 2; }
mode="$1"; tcs="$(cd "$2" && pwd)"; mkdir -p "$3"; out="$(cd "$3" && pwd)"
tc() { case "$1" in changed) echo "$out/toolchain" ;; *) echo "$tcs/lean-$1-linux" ;; esac; }
with() { local v="$1"; shift; PATH="$(tc "$v")/bin:$PATH" "$@"; }
revision="$(cat "$here/../conservativity/revision")"
quiet() { local log="$out/$1.log"; shift; "$@" > "$log" 2>&1 || { grep -A12 '^error' "$log" | head -60; echo "run: failed, see $log" >&2; exit 1; }; }

# The package, copied for a version and built with it.
package() {
  local v="$1"; shift
  mkdir -p "$out/package-$v"
  cp -r "$here"/{NatRecursion,NatFixtures,*.lean,*.tsv,lakefile.toml,lake-manifest.json} "$out/package-$v/"
  echo "leanprover/lean4:v${v/changed/4.37.1}" > "$out/package-$v/lean-toolchain"
  quiet "package-$v" with "$v" lake --dir "$out/package-$v" build "$@"
}
bin() { echo "$out/package-$1/.lake/build/bin/$2"; }
lib() { echo "$out/package-$1/.lake/build/lib/lean"; }
conversion() {
  LEAN_PATH="$(lib "$1")" with "$1" lean "$here/NatFixtures/Conversion.lean" | sed "s/^/$1\t/" > "$out/conversion-$1.tsv"
  diff <(grep -P "^\Q$1\E\t" "$here/conversion.tsv") "$out/conversion-$1.tsv"
  echo "conversion on $1: as expected"
}

case "$mode" in
small)
  python3 "$here/ledger.py" --self-test; python3 "$here/expected.py" --self-test
  # The baseline has no part in judging, so it builds only what it needs.
  package 4.36.0 inventory NatFixtures NatFixtures.Reduction NatRecursion.Instance NatRecursion.General
  package 4.37.1
  package 4.38.0-rc2
  mkdir -p "$out/fixtures/NatFixtures"
  cp "$(lib 4.36.0)"/NatFixtures/Clients.olean "$out/fixtures/NatFixtures/"
  with 4.36.0 "$(bin 4.36.0 inventory)" "$out/fixtures" "$here/excluded-none.tsv" "$out/fixtures.tsv" "$out/fixtures.records"
  grep NatFixtures "$out/fixtures.tsv" | diff "$here/fixtures-4.36.0.tsv" -
  for v in 4.36.0 4.37.1 4.38.0-rc2; do conversion "$v"; done
  # A module that would be taken for one of Lean's or of this study's is refused, and not passed over.
  for m in Init NatRecursion; do
    rm -rf "${out:?}/reserved"; mkdir -p "$out/reserved/$m"
    cp "$(lib 4.37.1)"/NatFixtures/Clients.olean "$out/reserved/$m/Hidden.olean"
    if with 4.37.1 "$(bin 4.37.1 inventory)" "$out/reserved" "$here/excluded-none.tsv" \
      "$out/reserved.tsv" "$out/reserved.records" > "$out/reserved.log" 2>&1; then echo "run: a module $m.Hidden is passed over" >&2; exit 1; fi
    grep -q "the module $m.Hidden has a name that is reserved" "$out/reserved.log"
  done
  python3 "$here/pairs.py" "$tcs" "$out"
  # On the release a client that computes doesn't build. That it doesn't is the check.
  for v in 4.37.1 4.38.0-rc2; do
    if with "$v" lake --dir "$out/package-$v" build NatFixtures.Reduction > "$out/reduction-$v.log" 2>&1; then
      echo "run: NatFixtures.Reduction builds on the release $v" >&2; exit 1; fi
    grep -q 'failed to reduce' "$out/reduction-$v.log"
    echo "== the controls on $v"
    LEAN_RELEASE="$(tc "$v")/lib/lean" LEAN_PATH="$(lib "$v")" with "$v" "$(bin "$v" controls)" \
      "$here/fixtures-4.36.0.tsv" "$out/fixtures.records"
  done ;;
core)
  if [ ! -e "$out/toolchain" ]; then
    # Hard links: `core.py` replaces files and never writes through them, and `patch` makes a new file.
    cp -al "$(tc 4.37.1)" "$out/toolchain.new"
    cp --remove-destination "$(tc 4.37.1)/src/lean/Init/WF.lean" "$out/toolchain.new/src/lean/Init/WF.lean"
    patch -d "$out/toolchain.new" -p1 --fuzz=0 < "$here/core.patch"
    mv "$out/toolchain.new" "$out/toolchain"
  fi
  python3 "$here/core.py" "$out/toolchain" "$out/core.state" "${4:-3000}" Init Std Lean ;;
trees)
  python3 "$here/core.py" "$out/toolchain" "$out/core.state" 0 Init Std Lean  # stops here unless all of it is there
  for a in release rebuilt; do
    [ -e "$out/$a" ] && continue
    mkdir "$out/$a.new"; git -C "$repo" archive "$revision" | tar -x -C "$out/$a.new"
    if [ $a = release ]; then python3 "$here/../conservativity/candidate.py" make "$out/$a.new" "$out/pins.tsv"
    else patch -d "$out/$a.new" -s -p1 --fuzz=0 < "$here/port.patch"; fi
    mv "$out/$a.new" "$out/$a"
  done
  modules=(KicsLean bench Cleap CleapTests CleapCompat CleapBridge AuditInventory AuditFixtures audit)
  quiet release with 4.37.1 lake --dir "$out/release" build "${modules[@]}"
  quiet rebuilt with changed lake --dir "$out/rebuilt" build "${modules[@]}"
  quiet rebuilt-rest with changed lake --dir "$out/rebuilt" build
  package changed NatFixtures NatFixtures.Reduction NatRecursion.Instance
  conversion changed
  # The production audit, with production's own limits. One test recurses on a pair of measures on purpose.
  (cd "$out/rebuilt" && with changed lake exe audit > "$out/audit.log" 2>&1) || true
  # Every violation that it counts must be one of that test's, of which there are three.
  grep '^audit: 3 violation(s) in [0-9]* declarations$' "$out/audit.log"
  [ "$(grep -c '^R9 classical: Cleap.Tests.BodyUses.onPair.eq_def: ' "$out/audit.log")" = 3 ] ;;
judge)
  base="$(cd "$4" && pwd)"
  [ "$(git -C "$base" rev-parse HEAD)" = "$revision" ] && git -C "$base" diff --quiet HEAD ||
    { echo "run: $base isn't $revision, unchanged" >&2; exit 1; }
  # What there is to judge comes from the targets and the sources, on each side, and not from what was compiled.
  for t in "$base" "$out/release" "$out/rebuilt"; do
    python3 "$here/expected.py" "$t" "$t/.lake/build/lib/lean" "$here/excluded.tsv"; done
  with 4.36.0 "$(bin 4.36.0 inventory)" "$base/.lake/build/lib/lean" "$here/excluded.tsv" \
    "$out/baseline.tsv" "$out/baseline.records"
  check() { # ARM VERSION TREE
    rm -rf "${out:?}/judged-$1"
    LEAN_RELEASE="$(tc 4.37.1)/lib/lean" with "$2" "$(bin 4.37.1 check)" "$out/$3/.lake/build/lib/lean" \
      "$here/excluded.tsv" "$out/baseline.tsv" "$out/baseline.records" "$out/judged-$1" "$1" > "$out/judged-$1.log" 2>&1 || true; }
  check frozen 4.37.1 release & check rebuilt changed rebuilt & wait
  check stock 4.37.1 release
  # `refused` is right for each: some tools still need choice. `ledger.py` decides whether anything else is wrong.
  for a in stock frozen rebuilt; do
    echo "== $a"; cat "$out/judged-$a.log"
    [ "$(tail -1 "$out/judged-$a.log")" = refused ] || { echo "run: the $a run didn't end as it should" >&2; exit 1; }
  done
  python3 "$here/ledger.py" "$out" "$here" ;;
next)
  v=4.38.0-rc2
  if [ ! -e "$out/next" ]; then
    mkdir "$out/next.new"; git -C "$repo" archive "$revision" | tar -x -C "$out/next.new"
    python3 "$here/../conservativity/candidate.py" make "$out/next.new" "$out/next-pins.tsv"
    echo "leanprover/lean4:v$v" > "$out/next.new/lean-toolchain"; mv "$out/next.new" "$out/next"
  fi
  # `Audit.Types` doesn't build there, nor what imports it. Each library is built as far as it goes.
  for l in KicsLean CleapSource Cleap CleapTests CleapCompat CleapBridge AuditInventory AuditRegistration AuditFixtures bench; do
    with "$v" lake --dir "$out/next" build "$l"; done > "$out/next.log" 2>&1 || true
  # The files that fail of themselves. Another one is a change that somebody should look at.
  sed -n 's/^error: \([A-Za-z0-9/]*\)\.lean:.*/\1/p' "$out/next.log" | sort -u | diff "$here/evidence/next-failed.txt" -
  python3 "$here/expected.py" "$out/next" "$out/next/.lake/build/lib/lean" "$here/excluded.tsv" "$here/evidence/next-absent.tsv"
  python3 "$here/ledger.py" --next "$out" "$here" cut
  for a in stock frozen; do
    rm -rf "${out:?}/next-$a"
    LEAN_RELEASE="$(tc "$v")/lib/lean" with "$v" "$(bin "$v" check)" "$out/next/.lake/build/lib/lean" \
      "$here/excluded.tsv" "$out/next-baseline.tsv" "$out/baseline.records" "$out/next-$a" "$a" > "$out/next-$a.log" 2>&1 || true &
  done; wait
  for a in stock frozen; do echo "== $a"; cat "$out/next-$a.log"; [ "$(tail -1 "$out/next-$a.log")" = refused ]; done
  python3 "$here/ledger.py" --next "$out" "$here" compare ;;
outside) python3 "$here/outside.py" "$out" "$(tc 4.37.1)" ;;
*) echo "run: $mode?" >&2; exit 2 ;;
esac
