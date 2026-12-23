#!/usr/bin/env bash
# Step I17B (doc/TASK-I17B.md): from a clean checkout to a verdict, on Lean 4.37.1, in a copy of the sources.
#
#   run.sh example [OUT]            the proofs, the controls, and eight declarations of CLeaP
#   run.sh full BASELINE [OUT]      every audited declaration; BASELINE is a checkout of the revision in
#                                   `revision`, built with its own toolchain (4.36.0)
#
# OUT (default scripts/conservativity/out) gets the candidate tree, the certificate, the verdicts, `evidence.json`, and
# one log for each stage. Lean is what `lake` runs in a directory with that toolchain's pin, as elan arranges.
# Without elan, name the toolchains' `bin` directories in LEAN_4_36_0 and LEAN_4_37_1.
#
# Nothing here writes to the checkout, or changes the production build.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
usage() { sed -n '2,13p' "$0" | cut -c3-; exit 2; }
mode="${1:-}"
case "$mode" in
  example) out="${2:-$here/out}" ;;
  full) [ $# -ge 2 ] || usage; baseline="$(cd "$2" && pwd)"; out="${3:-$here/out}" ;;
  *) usage ;;
esac
mkdir -p "$out"; out="$(cd "$out" && pwd)"
revision="$(cat "$here/revision")"
tree="$out/candidate"
failed=0

# Runs a command with a toolchain first in PATH, if one is named.
on() { local bin="$1"; shift; PATH="${bin:+$bin:}$PATH" "$@"; }
new() { on "${LEAN_4_37_1:-}" "$@"; }
old() { on "${LEAN_4_36_0:-}" "$@"; }
stage() { echo "== $1"; }
# A stage that must succeed, and one whose failure is a finding: noted, and the rest still runs.
must() { local log="$out/$1.log"; shift; "$@" > "$log" 2>&1 || { tail -40 "$log"; echo "run: failed, see $log" >&2; exit 1; }; tail -2 "$log"; }
judged() { local log="$out/$1.log"; shift; "$@" > "$log" 2>&1 || failed=1; tail -20 "$log"; }

stage "the reference, its laws, the comparison with the stock recursion, and the tools"
must package new lake --dir "$here" build
stage "the required controls"
LEAN_PATH="$here/.lake/build/lib/lean" must controls new "$here/.lake/build/bin/controls"

stage "the candidate: revision $revision on $(sed 's/.*://' "$here/lean-toolchain")"
# A tree is used again only if it was made from the same revision, patch and script.
stamp="$(cat "$here/revision" "$here/candidate.patch" "$here/candidate.py" "$here/lean-toolchain" | sha256sum | cut -d' ' -f1)"
if [ "$(cat "$tree.stamp" 2>/dev/null)" != "$stamp" ]; then
  [ ! -e "$tree" ] || { echo "run: $tree is there already and isn't this candidate; name another OUT" >&2; exit 1; }
  mkdir "$tree"
  git -C "$repo" archive "$revision" | tar -x -C "$tree"
  must candidate python3 "$here/candidate.py" make "$tree" "$out/pins.tsv"
  echo "$stamp" > "$tree.stamp"
fi
# The kinds and the list of roots are copied from the audit into `Scope.lean`; they must still be the audit's.
python3 "$here/candidate.py" copies "$here/Scope.lean" "$tree/Audit/Main.lean"

in_tree() { (cd "$tree" && new "$@"); }
tools() { LEAN_PATH="$tree/.lake/build/lib/lean:$here/.lake/build/lib/lean" new "$here/.lake/build/bin/$1" "${@:2}"; }

# The copies of one module, rebuilt and judged; one line with the result.
judge_copy() {
  local m="$1" d="$2" verdict=accepted
  { in_tree lake env lean --run "$here/Scope.lean" "$d/all" "$m" &&
    python3 "$here/candidate.py" select "$d/names" "$d/all/scope.tsv" > "$d/scope.tsv" &&
    cp "$d/all/modules.txt" "$d/" &&
    tools rebuild "$d" "$d/certificate.olean" "$d/failures.tsv" &&
    tools verify "$d" "$budgets" "$d/certificate.olean" "$d/verdict.tsv"; } > "$d/log" 2>&1 || verdict=refused
  echo "$verdict $(wc -l < "$d/names") of $m" > "$d/result"
}

if [ "$mode" = example ]; then
  stage "the example's modules"
  mapfile -t modules < "$here/example/modules.txt"
  must build in_tree lake build "${modules[@]}" Audit.Inventory Audit.Load Cleap.Meta.Ext
  must scope in_tree lake env lean --run "$here/Scope.lean" "$out/all" "${modules[@]}"
  mkdir -p "$out/stock"
  cp "$out/all/modules.txt" "$out/stock/"
  python3 "$here/candidate.py" select "$here/example/scope.tsv" "$out/all/scope.tsv" > "$out/stock/scope.tsv"
  budgets="$here/example"
else
  [ "$(git -C "$baseline" rev-parse 'HEAD^{tree}')" = "$(git -C "$repo" rev-parse "$revision^{tree}")" ] &&
    git -C "$baseline" diff --quiet HEAD || { echo "run: $baseline isn't revision $revision, unchanged" >&2; exit 1; }
  stage "the whole candidate"
  must build in_tree lake build KicsLean bench Cleap CleapTests CleapCompat CleapBridge AuditInventory audit
  stage "its own audits, on the stock build: failures are expected and kept"
  # The file as it is in the revision: the candidate's copy no longer guards the messages that differ.
  git -C "$repo" show "$revision:Cleap/Bridge/AuditAll.lean" > "$out/AuditAll.lean"
  in_tree lake env lean -DmaxErrors=0 "$out/AuditAll.lean" > "$out/stock-audit.log" 2>&1 || true
  echo "$(grep -c 'error: T5 ' "$out/stock-audit.log" || true) generated types outside their profile, in $out/stock-audit.log"
  stage "the scope of both trees"
  must scope in_tree lake env lean --run "$here/Scope.lean" "$out/stock"
  budgets="$out/baseline"
  (cd "$baseline" && must scope-baseline old lake env lean --run "$here/Scope.lean" "$budgets")
fi

stage "rebuilding the proofs"
judged rebuild tools rebuild "$out/stock" "$out/certificate.olean" "$out/failures.tsv"
stage "judging them"
judged verify tools verify "$out/stock" "$budgets" "$out/certificate.olean" "$out/verdict.tsv"
if [ "$mode" = full ]; then
  stage "what the scope doesn't see: further copies of equation lemmas, and pins outside the main environment"
  must copies in_tree lake env lean --run "$here/Copies.lean" "$out/stock" "$out/copies.tsv"
  printf 'Compat.ev\tCleapCompat.With\nCompat.ev\tCleapCompat.Without\n' >> "$out/copies.tsv"
  # Imported by itself, a module shows its own copy.
  for m in $(cut -f2 "$out/copies.tsv" | sort -u); do
    d="$out/copies/$m"
    mkdir -p "$d"
    awk -F'\t' -v m="$m" '$2 == m { print $1 }' "$out/copies.tsv" > "$d/names"
    judge_copy "$m" "$d" &
    while [ "$(jobs -rp | wc -l)" -ge 3 ]; do wait -n || true; done
  done
  wait
  cat "$out"/copies/*/result
  if grep -qv '^accepted' "$out"/copies/*/result; then failed=1; fi
  stage "the pins, and the definitions that need the axiom"
  judged pins python3 "$here/candidate.py" pins "$out/pins.tsv" "$out/verdict.tsv" "$out"/copies/*/verdict.tsv
  judged relevance in_tree lake env lean --run "$here/Relevance.lean" "$out/stock" "$out/relevance.tsv"
fi
new python3 "$here/candidate.py" seal "$here" "$repo" "$out" "$mode" "$failed"
[ "$failed" = 0 ] || { echo "run: not everything passed; see the logs in $out" >&2; exit 1; }
echo "run: everything passed"
