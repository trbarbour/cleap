#!/usr/bin/env bash
# CT2 (integration rule I1, doc/CHECKS.md "Integration rules"): the trace is a grow-only set.
# doc/TRACE.md is frozen at section 129; each later entry is its own file doc/trace/<STEP>.md,
# keyed by the step's id, so two branches never append at the same point and no number is raced.
# Fails when:
#   - doc/TRACE.md gains a numbered section heading above 129;
#   - a reference "TRACE §N" (N <= 129) names no heading of doc/TRACE.md;
#   - a reference "TRACE §N" names N > 129 (use "TRACE <STEP>");
#   - a reference "TRACE <STEP>" or "TRACE round-<YYYY-MM-DD>" names no such file in doc/trace/;
#   - a file in doc/trace/ other than README.md has no level-1 heading on its first line.
# Usage: scripts/check-trace.sh [ROOT]   (default: the repository root)
#        scripts/check-trace.sh --self-test   (each fault above is rejected; a good tree passes)
set -euo pipefail
if [ "${1:-}" = --self-test ]; then
  me="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
  t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
  mk() { rm -rf "$t/r"; mkdir -p "$t/r/doc/trace"
    printf '# Trace\n\n## 1. First\n\n## 129. Last\n' > "$t/r/doc/TRACE.md"
    printf '# Step X1\n' > "$t/r/doc/trace/X1.md"
    printf '# Design round\n' > "$t/r/doc/trace/round-2026-12-20.md"
    printf 'See TRACE §1, TRACE §129, TRACE X1 and TRACE round-2026-12-20.\n' > "$t/r/doc/a.md"; }
  mk; "$me" "$t/r" >/dev/null 2>&1 || { echo "check-trace self-test: a good tree was rejected" >&2; exit 1; }
  bad() { if "$me" "$t/r" >/dev/null 2>&1; then echo "check-trace self-test: accepted $1" >&2; exit 1; fi; }
  mk; printf '\n## 130. New\n' >> "$t/r/doc/TRACE.md"; bad "a section above 129 in doc/TRACE.md"
  mk; printf 'TRACE §7\n' >> "$t/r/doc/a.md"; bad "a reference to a missing section"
  mk; printf 'TRACE §130\n' >> "$t/r/doc/a.md"; bad "a numbered reference above 129"
  mk; printf 'TRACE Y2\n' >> "$t/r/doc/a.md"; bad "a step reference with no file"
  mk; printf 'TRACE round-2026-12-21\n' >> "$t/r/doc/a.md"; bad "a design-round reference with no file"
  mk; printf 'no heading\n' > "$t/r/doc/trace/Z3.md"; bad "an entry file with no heading"
  echo "check-trace self-test: ok"; exit 0
fi
root="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
cd "$root"
frozen=129
fail=0
err() { echo "check-trace: $*" >&2; fail=1; }

headings=$(grep -oE '^## [0-9]+\.' doc/TRACE.md | grep -oE '[0-9]+' | sort -n | uniq)
for n in $headings; do
  [ "$n" -le "$frozen" ] || err "doc/TRACE.md has section $n above the frozen $frozen: write doc/trace/<STEP>.md instead"
done

files=$( (git ls-files -- '*.lean' '*.md' '*.sh' '*.toml' '*.yml' 2>/dev/null || find . -name '*.lean' -o -name '*.md') | grep -v '^scripts/check-trace.sh$')
refs=$(grep -oHE 'TRACE(\.md)? §[0-9]+' $files 2>/dev/null || true)
while IFS= read -r r; do
  [ -n "$r" ] || continue
  f=${r%%:*}; n=$(grep -oE '[0-9]+$' <<<"$r")
  if [ "$n" -gt "$frozen" ]; then err "$f: \"TRACE §$n\" is above the frozen $frozen; cite \"TRACE <STEP>\""
  elif ! grep -qxF "$n" <<<"$headings"; then err "$f: \"TRACE §$n\" names no heading of doc/TRACE.md"; fi
done <<<"$refs"

srefs=$(grep -oHE 'TRACE ([A-Z][A-Z0-9]*[0-9][a-z]?|round-[0-9]{4}-[0-9]{2}-[0-9]{2})\b' $files 2>/dev/null || true)
while IFS= read -r r; do
  [ -n "$r" ] || continue
  f=${r%%:*}; s=${r##*TRACE }
  [ -f "doc/trace/$s.md" ] || err "$f: \"TRACE $s\" has no file doc/trace/$s.md"
done <<<"$srefs"

for t in doc/trace/*.md; do
  [ -e "$t" ] || continue
  [ "$(basename "$t")" = README.md ] && continue
  head -1 "$t" | grep -qE '^# ' || err "$t: the first line is not a level-1 heading"
done

[ "$fail" -eq 0 ] && echo "check-trace: ok"
exit "$fail"
