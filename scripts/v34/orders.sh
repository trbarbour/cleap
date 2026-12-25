#!/usr/bin/env bash
# Step V34, item 2: the order of imports. Two modules each say how `x + 1` is read, and neither changes any value:
# `Succ` as `Nat.succ x`, and `Usual` as Lean's own rule does. Lean tries the rule of the later import first. Modules
# that import them in either order, and the units before or after them, ask the same questions. Everything is compiled
# in a directory of its own, which is removed. Run it from the repository's root after `lake build`.
# Appends the matrix's rows to $V34_OUT where that is set.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

cat > "$dir/Succ.lean" <<'EOF'
import Cleap.Bridge.V20Filter
macro_rules | `($x + 1) => `(Nat.succ $x)
EOF
cat > "$dir/Usual.lean" <<'EOF'
import Cleap.Bridge.V20Filter
macro_rules | `($x + 1) => `(binop% HAdd.hAdd $x 1)
EOF

path=$(lake env printenv LEAN_PATH):$dir
for m in Succ Usual; do LEAN_PATH=$path lean -R "$dir" -o "$dir/$m.olean" "$dir/$m.lean"; done
ask() { # what, then the imports in their order
  local what=$1; shift
  { printf 'import %s\n' "$@"; echo "#eval Cleap.Bridge.V34Matrix.trySetting \"$what\""; } > "$dir/Ask.lean"
  LEAN_PATH=$path lean -R "$dir" "$dir/Ask.lean"
}
ask "plain" Cleap.Bridge.V34Matrix
ask "imports: units, Usual" Cleap.Bridge.V34Matrix Usual
ask "imports: Succ, Usual, units" Succ Usual Cleap.Bridge.V34Matrix
ask "imports: Usual, Succ, units" Usual Succ Cleap.Bridge.V34Matrix
ask "imports: units, Succ, Usual" Cleap.Bridge.V34Matrix Succ Usual
ask "imports: units, Usual, Succ" Cleap.Bridge.V34Matrix Usual Succ
