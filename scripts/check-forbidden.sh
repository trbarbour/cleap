#!/usr/bin/env bash
# Text check for forbidden Lean keywords in the KicsLean sources.
# Enforces the TASK.md acceptance criterion "No sorry, partial, unsafe,
# implemented_by, partial_fixpoint or @[extern] anywhere (checked with grep)",
# plus admit, native_decide, termination_by and decreasing_by (L3, L9, D3).
# Deliberately strict: comments and strings count too. See doc/CHECKS.md.
# The audit tool (Audit/) is excluded: it names these keywords to detect them.
# In Experiments/ (doc/TASK-3x.md), metaprogram sources may use `partial def`, as Lean's own
# metaprograms do; they are exempt by the explicit list below, never by a pattern. The code
# they generate is checked semantically instead (Experiments/Audit.lean).
# The same holds for the metaprograms of the Cleap generator (doc/TASK-3y.md, Rules); the code
# they generate is checked by `#audit_generated` in Cleap/Tests/Audit.lean.
set -euo pipefail
cd "$(dirname "$0")/.."

pattern='\b(sorry|admit|partial|unsafe|implemented_by|partial_fixpoint|extern|native_decide|termination_by|decreasing_by)\b'

# Metaprogram sources of the step 3 experiments. Each entry must exist, so that the list
# cannot go stale silently.
exempt=(
  'Experiments/Meta/LiftFun.lean'
  'Experiments/Meta/LiftType.lean'
  'Experiments/Meta/Audit.lean'
  'Cleap/Meta/Admissible.lean'
  'Cleap/Meta/Alts.lean'
  'Cleap/Meta/Audit.lean'
  'Cleap/Meta/AuditChecks.lean'
  'Cleap/Meta/CaseTree.lean'
  'Cleap/Meta/Connect.lean'
  'Cleap/Meta/Evidence.lean'
  'Cleap/Meta/Goodness.lean'
  'Cleap/Meta/Keys.lean'
  'Cleap/Meta/Lift.lean'
  'Cleap/Meta/MonoTac.lean'
  'Cleap/Meta/Names.lean'
  'Cleap/Meta/Plan.lean'
  'Cleap/Meta/PairEnvEmit.lean'
  'Cleap/Meta/PairGen.lean'
  'Cleap/Meta/PairTarget.lean'
  'Cleap/Meta/Surface.lean'
  'Cleap/Meta/Types.lean'
  'Cleap/Meta/Typing.lean'
  # Step I17: a test that compiles one definition by each forbidden kind of recursion and requires that the
  # audit refuses it.
  'Cleap/Tests/BodyUses.lean'
)
for f in "${exempt[@]}"; do
  if [ ! -f "$f" ]; then
    echo "check-forbidden: exempt file $f does not exist" >&2
    exit 1
  fi
done

# Usage: check-forbidden.sh [FILE ...]  (default: the library, bench, experiment and Cleap sources)
if [ "$#" -gt 0 ]; then
  files=("$@")
else
  mapfile -t candidates < <(git ls-files -- 'KicsLean.lean' 'KicsLean/*.lean' 'Bench*.lean' \
    'Bench/*.lean' 'Experiments.lean' 'Experiments/*.lean' 'Cleap.lean' 'Cleap/*.lean' \
    'CleapTests.lean' 'CleapCompat/*.lean')
  files=()
  for f in "${candidates[@]}"; do
    skip=0
    for e in "${exempt[@]}"; do [ "$f" = "$e" ] && skip=1; done
    [ "$skip" -eq 0 ] && files+=("$f")
  done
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
