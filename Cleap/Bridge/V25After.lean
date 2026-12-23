import Cleap.Bridge.V25Without
import Cleap.Bridge.V24Checker
import Audit.Load

/-!
# Cleap.Bridge.V25After: a client that imports the checker of refusal G3 after the unit (step V25)

doc/TASK-V25.md T1, the second case, and T2: the environment as it was before the import, checked in the same
process and after a validation with the checker. An answer that depended on what was loaded before would show.
-/

namespace Cleap.Bridge.V25

open Lean Meta

/-- info: "accepted" -/
#guard_msgs in
#eval show MetaM _ from do return ← verdict

/-- info: ("accepted", "refused:", true, "accepted") -/
#guard_msgs in
#eval show MetaM _ from do
  let own ← getEnv
  let granted ← verdict
  setEnv (← ofExcept (← Audit.load #[`Cleap.Bridge.V25Without]))
  let before ← verdict
  let ordinary := before == (← verdict .ordinary)
  setEnv own
  return (granted, (before.take 8).toString, ordinary, ← verdict)

end Cleap.Bridge.V25
