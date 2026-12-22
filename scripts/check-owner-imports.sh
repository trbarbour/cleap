#!/usr/bin/env bash
# Step B7 (doc/TASK-B7.md Y7, O8): the internal module of an owned lift is imported only by its
# owner's modules. The product lift's internal module `Cleap.Std.ProdCore` (the derivation and the
# typing table, without the instances) is the one internal module today; clients import the public
# module `Cleap.Std.Prod`. Any other importer is flagged. See doc/CHECKS.md, CO1.
#
# The owners below are those of `liftOwners` (Cleap/Meta/Connect.lean) whose deriving module is not
# their public module; the self-test checks that each listed owner module is named there.
#
# Usage: check-owner-imports.sh [TREE]   check every module of TREE (default: the repository)
#        check-owner-imports.sh --self-test
#          O1: the fixture tree scripts/fixtures/owner-imports-bad must be flagged;
#          O2: the real tree must pass (its documented importers, below, are allowed);
#          O3: every owner module listed here is in `liftOwners`.
set -euo pipefail
cd "$(dirname "$0")/.."

# internal module | owner's modules (space-separated)
owners=(
  "Cleap.Std.ProdCore|Cleap.Std.Prod Cleap.Std.ProdCore Cleap.Std.ProdJoint Cleap.Std.ProdStep Cleap.Std.ProdModel Cleap.Std.ProdInst Cleap.Std.ProdBranch Cleap.Std.ProdDemand Cleap.Std.ProdGen Cleap.Std.ProdProj Cleap.Std.ProdLegal Cleap.Std.ProdProjSem"
)
# Documented importers outside the owner, each a test of the internal module itself.
allowed=(
  # Step P6 (doc/TASK-P6.md I4): the internal module alone shows the lift without `Semantics`.
  "Cleap.Bridge.ProdCoreOnly"
  # Step P19 (doc/TASK-P19.md T2): a pair without the owner's instances is the one client of the
  # reasons "legality declined: product" and "typing: pair result"; the public module removes both.
  "Cleap.Tests.P19Fixtures"
)

if [ "${1:-}" = "--self-test" ]; then
  set +e
  out=$(./scripts/check-owner-imports.sh scripts/fixtures/owner-imports-bad 2>&1 >/dev/null)
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -q 'Client imports Cleap.Std.ProdCore, the internal module' <<<"$out"; then
    echo "check-owner-imports: the fixture importing Cleap.Std.ProdCore was not flagged (O1)" >&2
    exit 1
  fi
  ./scripts/check-owner-imports.sh >/dev/null || {
    echo "check-owner-imports: the real tree was flagged (O2)" >&2
    exit 1
  }
  for o in "${owners[@]}"; do
    for m in ${o#*|}; do
      grep -q "\`$m" Cleap/Meta/Connect.lean || {
        echo "check-owner-imports: $m is not an owner module in liftOwners (O3)" >&2
        exit 1
      }
    done
  done
  echo "check-owner-imports: flags its fixture and accepts the tree"
  exit 0
fi

tree="${1:-.}"
mapfile -t files < <(cd "$tree" && find . -name '*.lean' -not -path './.lake/*' \
  -not -path './scripts/fixtures/*' | sed 's|^\./||' | sort)
[ "${#files[@]}" -gt 0 ] || { echo "check-owner-imports: no modules under $tree" >&2; exit 2; }

bad=0
for f in "${files[@]}"; do
  mod="${f%.lean}"
  mod="${mod//\//.}"
  # Lean's own header parser, as in check-source-deps.sh: every import form Lean accepts is seen.
  json=$(lean --deps-json "$tree/$f") || { echo "check-owner-imports: lean could not read $f" >&2; exit 2; }
  # lean reports a header it refuses in the output, with exit code 0 and no imports (step I15, N3).
  grep -q '"errors":\[\]' <<<"$json" || { echo "check-owner-imports: lean reports header errors in $f: $json" >&2; exit 2; }
  while IFS= read -r m; do
    for o in "${owners[@]}"; do
      internal="${o%%|*}"
      [ "$m" = "$internal" ] || continue
      ok=0
      for x in ${o#*|} "${allowed[@]}"; do [ "$x" = "$mod" ] && ok=1; done
      if [ "$ok" -eq 0 ]; then
        echo "check-owner-imports: $mod imports $internal, the internal module of an owned lift, outside its owner's modules; import the public module instead" >&2
        bad=1
      fi
    done
  done < <(grep -oE '"module":"[^"]*"' <<<"$json" | sed -E 's/^"module":"(.*)"$/\1/')
done

[ "$bad" -eq 0 ] || exit 1
echo "check-owner-imports: ${#files[@]} modules; internal modules imported only by their owners (and ${#allowed[@]} documented tests)"
