#!/usr/bin/env bash
# S3 of doc/TASK-3y.md: the import-only compatibility check compares two modules that must be
# identical below their first line (`import Cleap` in one, a comment in the other). Lean builds
# both and checks their pinned `#print` output (`lake build CleapCompat`); this script checks
# that they really are the same module. See doc/CHECKS.md, C6.
set -euo pipefail
cd "$(dirname "$0")/.."
with=CleapCompat/With.lean
without=CleapCompat/Without.lean
[ "$(head -n 1 "$with")" = "import Cleap" ] || { echo "check-compat: $with must start with 'import Cleap'" >&2; exit 1; }
# The headers as Lean reads them (step I15, N3): a `module` header or an import of any form is seen.
for want in "$with|import Cleap" "$without|"; do
  header=$(python3 scripts/lean_header.py "${want%%|*}") || exit 1
  [ "$header" = "${want#*|}" ] || { echo "check-compat: ${want%%|*} must import '${want#*|}' alone, and has: $header" >&2; exit 1; }
done
if ! diff <(tail -n +2 "$with") <(tail -n +2 "$without") >/dev/null; then
  echo "check-compat: $with and $without differ below their first line" >&2
  diff <(tail -n +2 "$with") <(tail -n +2 "$without") >&2 || true
  exit 1
fi
echo "check-compat: the two modules are identical below their imports"
