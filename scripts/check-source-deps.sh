#!/usr/bin/env bash
# Step S1 (doc/TASK-S1.md, Rules): the source semantics library CleapSource stays independent
# of the runtime and the generator. Every module under Cleap/Source/ may import only Lean core
# (Init, Std, Lean) and other modules under Cleap/Source/ that exist there. Anything else —
# KicsLean, Cleap.Meta, Cleap.Prelude, generated code — is rejected. An allowlist, not a
# denylist, so a new forbidden library cannot slip through. See doc/CHECKS.md, CS1.
#
# Usage: check-source-deps.sh [TREE]   check TREE/Cleap/Source (default: the repository)
#        check-source-deps.sh --self-test
#          D1: the fixture tree scripts/fixtures/source-deps-bad must be rejected;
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
  # Import commands, with Lean's optional `public`/`private`/`meta` modifiers; one or more
  # module names may follow `import`.
  while IFS= read -r mods; do
    for m in $mods; do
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
    done
  done < <(sed -nE 's/^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+//p' "$f" \
             | sed -E 's/--.*$//')
done

[ "$bad" -eq 0 ] || exit 1
echo "check-source-deps: ${#files[@]} modules under $dir import only Lean core and each other"
