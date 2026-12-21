import Cleap.Prelude
import KicsLean.AltBound
theorem CleapLibraryModule.Cleap.PreludeAlts.runtime : True := trivial

/-!
# Cleap.PreludeAlts: the bound on alternatives of the prelude's combinators (step S4, A3)

The walker `cleap_alts` (`Cleap.Meta.Alts`) uses one lemma per construct of a lifted body. This
module gives the one for `Cleap.choice2` (`<|>`): two alternatives.
-/

namespace Cleap

open KicsLean in
/-- **`<|>` has two alternatives**, each with the bound. -/
theorem choice2_aw {α : Type} [NonDet α] [AltShape α] {A : Nat} (hA : 2 ≤ A) {i : ID}
    {a b : Unit → α} (ha : ∀ u, AltShape.AW A (a u)) (hb : ∀ u, AltShape.AW A (b u)) :
    AltShape.AW A (choice2 i a b) :=
  AltShape.choice hA fun k hk => match k, hk with
    | 0, _ => ha ()
    | 1, _ => hb ()

/-- info: 'Cleap.choice2_aw' depends on axioms: [propext] -/
#guard_msgs in #print axioms choice2_aw

end Cleap
