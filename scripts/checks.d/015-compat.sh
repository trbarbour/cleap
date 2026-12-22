# group: b
. scripts/checks-lib.sh

# 1c. The import-only compatibility check (S3, doc/TASK-3y.md) rejects modules that differ.
tmp=$(mktemp -d)
cp -r scripts CleapCompat "$tmp"/
echo "def extra := 0" >> "$tmp/CleapCompat/Without.lean"
if (cd "$tmp" && ./scripts/check-compat.sh >/dev/null 2>&1); then
  fail "check-compat.sh accepted modules that differ"
fi
rm -rf "$tmp"
