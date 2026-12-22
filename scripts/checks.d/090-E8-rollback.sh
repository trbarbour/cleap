# group: a
. scripts/checks-lib.sh

# 9. Step E8 (doc/TASK-E8.md H1, acceptance 1): no generator rolls back by hand. Only the shared
#    wrapper (Cleap/Meta/Atomic.lean) sets the environment back; a generator that catches a kernel
#    error and carries on would keep Lean's recovery axiom. Code lines only (comments ignored).
hand=$(grep -nE '\bsetEnv\b' Cleap/Meta/*.lean Cleap/Bridge/GraphGen.lean \
  | grep -v '^Cleap/Meta/Atomic.lean:' | grep -vE '^[^:]+:[0-9]+:\s*--' || true)
[ -z "$hand" ] || fail "a generator restores the environment by hand, outside Cleap/Meta/Atomic.lean (E8 H1): $hand"
