import Cleap.Bridge.V24Decide

/-!
# Cleap.Bridge.V24Checker: the exception to refusal G3 for `List.filter`'s class, where this is imported (steps V24.4, V25)

doc/TASK-V24.md S7, doc/TASK-V25.md H2 and H4. Production looks the two elaborators up by their names and
this module's (`PairGen.G3Policy.checker`), in the environment that it checks. Importing the module is all that
is needed.

`obligation` is `V24Decide.obligation`: it decides on the unit again each time, and states the obligation on the
unit's own term and table. `evidence` is the theorem that `#logic_occurrences` proves for the unit, and
production checks it. A unit outside the class, a limit of the analysis, or evidence that isn't this unit's
leaves the refusal as it is.
-/

namespace Cleap.Bridge.V24Checker

open Lean Meta Elab Term

/-- The unit whose level is `G`. -/
def unitOf (G : Name) : TermElabM Name := do
  let .str u "G" := G | throwError "`{G}` is not a unit's level"
  return u

/-- **What must be proved of a level.** Trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Obligation] def obligation : TermElab := fun stx _ => do
  let u ← unitOf stx[1].getId
  let some s ← V24Decide.subject? u | throwError "`{u}` is not a lifted unit"
  V24Decide.obligation s

/-- The theorem that is to prove it. Not trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Evidence] def evidence : TermElab := fun stx _ =>
  return mkConst ((← unitOf stx[1].getId) ++ `occObl)

end Cleap.Bridge.V24Checker
