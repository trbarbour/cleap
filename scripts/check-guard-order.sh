#!/usr/bin/env bash
# Guard order in metaprograms (step G10.4, doc/TASK-G10.md Y7; doc/CHECKS.md CG1).
# In `do` notation, a nested `(← e)` is lifted out of the expression and run before it, so in
# `c && (← f x!)` or `c || (← f x!)` the extraction `x!` runs even when the guard `c` fails, and
# panics (PR 273: `appFn!` on `Ty.nat`). A shape is read by a reader that returns its components
# (an option or a typed reason) instead. This text check rejects a line of a metaprogram source
# (Cleap/Meta, Cleap/Bridge) where a lifted `(← …)` after `&&` or `||` contains a panicking
# extraction (`[…]!`, `.name!`, `get!`). Comments count too: write the pattern in prose instead.
# A guard against the known shape, not a proof; the CI job's LEAN_ABORT_ON_PANIC (C2b) catches a
# panic that runs.
set -euo pipefail
cd "$(dirname "$0")/.."

pattern='(&&|\|\|)[[:space:]]*!?[[:space:]]*\(←[^)]*(\]!|[A-Za-z_]!)'

if [ "$#" -gt 0 ]; then
  files=("$@")
else
  mapfile -t files < <(git ls-files -- 'Cleap/Meta/*.lean' 'Cleap/Bridge/*.lean')
fi

# Known lines outside the binder and graph modules, each named in full (a changed line is checked
# again), with the reason it is not the hazard. Listed in doc/reports/REPORT-G10.md (Y7's list).
exempt_lines=(
  # Capability.lean, logic_correct%: no guard; both statements are decoded records (the keys exist).
  '  unless (← isDefEq (sa.get! `a) (ca.get! `a)) && (← isDefEq (sa.get! `e) (ca.get! `e)) do'
  # Capability.lean, logic_correct%: no guard; a claim's type always has these arguments.
  '        if (← isDefEq tArgs[tArgs.size - 3]! e) && (← isDefEq tArgs[tArgs.size - 2]! v) then'
  # Lift.lean: every `ms[i]` is a metavariable of `forallMetaTelescope`; `mvarId!` cannot fail.
  '    if bis[i]!.isInstImplicit && !(← ms[i]!.mvarId!.isAssigned) then'
)

bad=$(grep -nHE "$pattern" "${files[@]}" || true)
for line in "${exempt_lines[@]}"; do
  bad=$(printf '%s\n' "$bad" | grep -vF -- "$line" || true)
done
bad=$(printf '%s\n' "$bad" | sed '/^$/d')
if [ -n "$bad" ]; then
  echo "check-guard-order: a lifted (← …) with a panicking extraction beside a Boolean guard:" >&2
  echo "$bad" >&2
  exit 1
fi
echo "check-guard-order: ${#files[@]} files, no extraction beside a guard"
