#!/usr/bin/env bash
# Text check for forbidden Lean keywords in the KicsLean sources.
# Enforces the TASK.md acceptance criterion "No sorry, partial, unsafe,
# implemented_by, partial_fixpoint or @[extern] anywhere (checked with grep)",
# plus admit, native_decide, termination_by and decreasing_by (L3, L9, D3).
# Deliberately strict: comments and strings count too. See doc/CHECKS.md.
# The audit tool (Audit/) is excluded: it names these keywords to detect them.
set -euo pipefail
cd "$(dirname "$0")/.."

pattern='\b(sorry|admit|partial|unsafe|implemented_by|partial_fixpoint|extern|native_decide|termination_by|decreasing_by)\b'

# Usage: check-forbidden.sh [FILE ...]  (default: the library and bench sources)
if [ "$#" -gt 0 ]; then
  files=("$@")
else
  mapfile -t files < <(git ls-files -- 'KicsLean.lean' 'KicsLean/*.lean' 'Bench.lean' 'Bench/*.lean')
fi
if [ "${#files[@]}" -eq 0 ]; then
  echo "check-forbidden: no source files found" >&2
  exit 1
fi

if grep -nwE "$pattern" "${files[@]}"; then
  echo "check-forbidden: forbidden keyword(s) found above" >&2
  exit 1
fi
echo "check-forbidden: ${#files[@]} files clean"
