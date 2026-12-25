import Cleap.Bridge.V34Matrix

/-!
# Cleap.Tests.V34Limits: limits on Lean's work, and the read after a failure (step V34)

doc/TASK-LEAN-PARALLEL-501.md, V34 items 2 and 3. Test module. The first question that this file asks about a unit is
one that fails, before Lean has made any unfolding equation for it here. After each failure the same question is asked
without the limit, and has to give the first plain answer again.
-/

namespace Cleap.Tests.V34Limits

open Lean Meta
open Cleap.Bridge
open Cleap.Bridge.V34Matrix

/-- `n` thousand heartbeats for each part that is run apart, as `set_option maxHeartbeats n` gives a command. -/
def heartbeats (n : Nat) : Ambient := fun x => withTheReader Core.Context ({ · with maxHeartbeats := n * 1000 }) x

/-- `set_option maxRecDepth n`. -/
def depth (n : Nat) : Ambient := fun x => withOptions (maxRecDepth.set · n) x

/-- What a caller could see of an earlier question: declarations, registered proofs, messages and the reducibility of
the unit's functions. -/
def traces : MetaM (Nat × Nat × Nat × List Bool) := do
  let env ← getEnv
  return (env.constants.map₂.toList.length, (Cleap.Meta.generatedProofExt.getState env).size,
    (← getThe Core.State).messages.toList.length,
    ← [`L, `G, `M1.L, `M1.G].mapM fun n => isIrreducible ((V34Unit.subject `honest).unit ++ n))

/-- The columns that answer. -/
def answers (t : Trial) : MetaM (List String) :=
  return (← row t).map (·.2)

/-- **Limits, from the tightest up**: each on the honest unit, and then the plain question. -/
def descend (what : String) (limits : List Nat) (limit : Nat → Ambient) : MetaM Unit := do
  let some honest := right[0]? | throwError "no unit"
  let before ← traces
  let tight ← limits.mapM fun n => do
    let limited ← limit n (answers honest)
    return (n, limited, ← answers honest)
  let plain ← answers honest
  unless tight.all (·.2.2 == plain) do throwError "a question after a failure has another answer"
  unless (← traces) == before do throwError "a failure leaves something behind"
  let failed := tight.filter fun (_, limited, _) => limited != plain
  unless !failed.isEmpty && failed.length < tight.length do throwError "the limits don't part"
  logInfo m!"{what}: some of the limits fail, some don't, and every later question has the plain answer"

/-! ## Failures first -/

/-- info: heartbeats: some of the limits fail, some don't, and every later question has the plain answer -/
#guard_msgs in
#eval descend "heartbeats" [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 5000] heartbeats

/-- info: depth: some of the limits fail, some don't, and every later question has the plain answer -/
#guard_msgs in
#eval descend "depth" [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 512] depth

/-! ## The matrix's rows -/

/--
info: plain, honest: accepted, sites 0 1r 2r
---
info: plain, renamed: accepted, sites 0 1r 2r
---
info: plain, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "plain"
/--
info: maxHeartbeats 5, honest: refused by the comparison
---
info: maxHeartbeats 5, renamed: refused by the comparison
---
info: maxHeartbeats 5, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "maxHeartbeats 5" (ambient := heartbeats 5)
/--
info: maxHeartbeats 100, honest: accepted, sites 0 1r 2r
---
info: maxHeartbeats 100, renamed: accepted, sites 0 1r 2r
---
info: maxHeartbeats 100, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "maxHeartbeats 100" (ambient := heartbeats 100)
/--
info: maxRecDepth 5, honest: refused by the obligation's elaboration
---
info: maxRecDepth 5, renamed: refused by the obligation's elaboration
---
info: maxRecDepth 5, succ: refused by the obligation's elaboration
-/
#guard_msgs in
#eval trySetting "maxRecDepth 5" (ambient := depth 5)
/--
info: maxRecDepth 13, honest: accepted, sites 0 1r 2r
---
info: maxRecDepth 13, renamed: accepted, sites 0 1r 2r
---
info: maxRecDepth 13, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "maxRecDepth 13" (ambient := depth 13)
/--
info: maxRecDepth 34, honest: accepted, sites 0 1r 2r
---
info: maxRecDepth 34, renamed: accepted, sites 0 1r 2r
---
info: maxRecDepth 34, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "maxRecDepth 34" (ambient := depth 34)

/--
info: synthInstance.maxHeartbeats 1, honest: accepted, sites 0 1r 2r
---
info: synthInstance.maxHeartbeats 1, renamed: accepted, sites 0 1r 2r
---
info: synthInstance.maxHeartbeats 1, succ: refused by the comparison
-/
#guard_msgs in
set_option synthInstance.maxHeartbeats 1 in
#eval trySetting "synthInstance.maxHeartbeats 1"
/--
info: synthInstance.maxSize 1, honest: accepted, sites 0 1r 2r
---
info: synthInstance.maxSize 1, renamed: accepted, sites 0 1r 2r
---
info: synthInstance.maxSize 1, succ: refused by the comparison
-/
#guard_msgs in
set_option synthInstance.maxSize 1 in
#eval trySetting "synthInstance.maxSize 1"
/--
info: pp.all true, honest: accepted, sites 0 1r 2r
---
info: pp.all true, renamed: accepted, sites 0 1r 2r
---
info: pp.all true, succ: refused by the comparison
-/
#guard_msgs in
set_option pp.all true in
#eval trySetting "pp.all true"
/--
info: pp.maxSteps 1, honest: accepted, sites 0 1r 2r
---
info: pp.maxSteps 1, renamed: accepted, sites 0 1r 2r
---
info: pp.maxSteps 1, succ: refused by the comparison
-/
#guard_msgs in
set_option pp.maxSteps 1 in
#eval trySetting "pp.maxSteps 1"

end Cleap.Tests.V34Limits
