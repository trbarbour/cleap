#!/usr/bin/env bash
# Step S1 (doc/TASK-S1.md, Rules): the source semantics library CleapSource stays independent
# of the runtime and the generator. Every module under Cleap/Source/ may import only Lean core
# (Init, Std, Lean) and other modules under Cleap/Source/ that exist there. Anything else —
# KicsLean, Cleap.Meta, Cleap.Prelude, generated code — is rejected. An allowlist, not a
# denylist, so a new forbidden library cannot slip through. See doc/CHECKS.md, CS1.
#
# Usage: check-source-deps.sh [TREE]   check TREE/Cleap/Source (default: the repository)
#        check-source-deps.sh --self-test
#          D1: the fixture tree scripts/fixtures/source-deps-bad must be rejected, and so must
#          scripts/fixtures/source-deps-split (the module name on the line after `import`);
#          D2: the real Cleap/Source must be accepted.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "${1:-}" = "--self-test" ]; then
  set +e
  out=$(./scripts/check-source-deps.sh scripts/fixtures/source-deps-bad 2>&1 >/dev/null)
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -q 'imports KicsLean.Core, outside' <<<"$out"; then
    echo "check-source-deps: the fixture importing KicsLean.Core was not rejected for it (D1)" >&2
    exit 1
  fi
  set +e
  out=$(./scripts/check-source-deps.sh scripts/fixtures/source-deps-split 2>&1 >/dev/null)
  rc=$?
  set -e
  if [ "$rc" -ne 1 ] || ! grep -q 'imports KicsLean.Core, outside' <<<"$out"; then
    echo "check-source-deps: the split-line import of KicsLean.Core was not rejected (D1b)" >&2
    exit 1
  fi
  ./scripts/check-source-deps.sh >/dev/null || {
    echo "check-source-deps: the real Cleap/Source was rejected (D2)" >&2
    exit 1
  }
  echo "check-source-deps: rejects its fixture and accepts Cleap/Source"
  exit 0
fi

tree="${1:-.}"
dir="$tree/Cleap/Source"
[ -d "$dir" ] || { echo "check-source-deps: $dir does not exist" >&2; exit 2; }

mapfile -t files < <(find "$dir" -name '*.lean' | sort)
[ "${#files[@]}" -gt 0 ] || { echo "check-source-deps: no modules under $dir" >&2; exit 2; }

bad=0
for f in "${files[@]}"; do
  # Lean's own header parser (`lean --deps-json`) lists the imports, so every form Lean accepts
  # (modifiers, several names per command, names on a later line, comments) is seen exactly as
  # Lean sees it. It parses the header only and resolves nothing, so the fixture need not build.
  json=$(lean --deps-json "$f") || { echo "check-source-deps: lean could not read $f" >&2; exit 2; }
  if ! grep -q '"errors":\[\]' <<<"$json"; then
    echo "check-source-deps: lean reports header errors in $f: $json" >&2
    bad=1
    continue
  fi
  while IFS= read -r m; do
    case "$m" in
      Init|Init.*|Std|Std.*|Lean|Lean.*) ;;
      Cleap.Source.*)
        rel="${m//./\/}.lean"
        if [ ! -f "$tree/$rel" ]; then
          echo "check-source-deps: $f imports $m, which is not a module under $dir" >&2
          bad=1
        fi ;;
      *)
        echo "check-source-deps: $f imports $m, outside Lean core and Cleap.Source" >&2
        bad=1 ;;
    esac
  done < <(grep -oE '"module":"[^"]*"' <<<"$json" | sed -E 's/^"module":"(.*)"$/\1/')
done

[ "$bad" -eq 0 ] || exit 1
echo "check-source-deps: ${#files[@]} modules under $dir import only Lean core and each other"
