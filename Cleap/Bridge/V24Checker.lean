import Cleap.Bridge.V24Decide

/-!
# Cleap.Bridge.V24Checker: the exception to refusal G3 for `List.filter`'s class, where this is imported (step V24.4)

doc/TASK-V24.md S7. Production asks an installed checker before it refuses by G3
(`PairGen.g3CheckerHook`). This module installs one: `V24Decide.noException?`, with the theorem that
`#logic_occurrences` proves for the unit. It decides on the unit again each time, and the theorem has to be a
registered generated proof of the obligation on the unit's own term and table. A unit outside the class, a
limit of the analysis, or evidence that isn't this unit's leaves the refusal as it is.
-/

namespace Cleap.Bridge.V24Checker

open Lean Meta
open Cleap.Bridge.V24Decide (subject? noException?)

/-- Why level `G` is not excepted from refusal G3; `none` if it is. -/
def check (G : Name) : MetaM (Option MessageData) := do
  let .str u "G" := G | return some m!"`{G}` is not a unit's level"
  let some s ← subject? u | return some m!"`{u}` is not a lifted unit"
  (noException? s (u ++ `occObl)).run'

initialize Cleap.Meta.PairGen.installG3Checker check

end Cleap.Bridge.V24Checker
