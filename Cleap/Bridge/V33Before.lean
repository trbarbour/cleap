import Cleap.Bridge.V24Checker
import Cleap.Bridge.V29Write

/-!
# Cleap.Bridge.V33Before: the obligation and the writer as production had them before step V33

Test-only. Steps V29 to V31 found what a scope can do to a text that is elaborated in it. Their tests ask the
validator about such texts, so these are kept: the statement here, and the writers in `Cleap.Bridge.V28Write` and
`Cleap.Bridge.V29Write`. Production has the templates of `Cleap.Bridge.V31Templates` for both.
-/

namespace Cleap.Bridge.V33Before

open Lean Meta Elab Term
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Bridge.V24Evidence (elabClosed)

/-- The obligation of a unit, on its data `u.occTerm`, `u.occOps`, elaborated where this is called. -/
def oblType (u : Subject) : TermElabM Expr := do
  let i (n : Name) := mkIdent (u.unit ++ n)
  elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α],
      Cleap.Bridge.V23Rec.Obl (@$(i `L) α inst) (@$(i `G) α inst) (@$(mkIdent u.matcher) α inst)
        (@$(i `occOps) α inst) $(i `occTerm)) : Prop))) (mkSort 0)

end Cleap.Bridge.V33Before
