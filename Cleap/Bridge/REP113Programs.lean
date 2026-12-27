import Cleap.Bridge.REP103Programs
import Cleap.Bridge.REP113Three

/-!
# Cleap.Bridge.REP113Programs: the kinds of environments of REP113Kinds and REP113Three, for programs (step REP113)

Brief REP113 of the work packages after #1033 (#1147); doc/DESIGN.md D24, D33, Q22. A kernel computation decides each
condition, and none is about the pieces.

* `Three₂`: `x₂` has at most three runs from the start. `Twice₂`: each value is shown by at most two of them.
* `Firm₂`: `x₂` can show both values, and shows them in the same tree if `x₁` is read first.
* **`Kinds`**: one of these holds, or `Even₂` of step REP103. **`kinds_env`**: then the nine tests give `y` and `2y` in
  one environment, wherever the pieces toss.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open Tr

deriving instance DecidableEq for Tr

variable {d : Tm [] Duo} {e e' : Part}

/-- **`x₂` has at most three runs from the start.** -/
def Three₂ (d : Tm [] Duo) : Prop := (second₂ d).size ≤ 3
instance : Decidable (Three₂ d) := inferInstanceAs (Decidable (_ ≤ _))

/-- **Each value is shown by at most two runs of `x₂`.** -/
def Twice₂ (d : Tm [] Duo) : Prop := ∀ v, ((second₂ d).sum fun t => cond (t.1 == v) 1 0) ≤ 2
instance : Decidable (Twice₂ d) := inferInstanceAs (Decidable (∀ _, _ ≤ _))

/-- **`x₂` can show both values, and shows them in the same tree if `x₁` is read first.** -/
def Firm₂ (d : Tm [] Duo) : Prop := colour ((second₂ d).map Prod.fst) = none ∧
  after₁ (fields d (placeOf d)) empty = before₁ (fields d (placeOf d)) empty
instance : Decidable (Firm₂ d) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The kinds of environments for which nine tests are proved to do**, besides those of steps REP80 and REP87. -/
def Kinds (d : Tm [] Duo) : Prop := Three₂ d ∨ Twice₂ d ∨ Firm₂ d ∨ Even₂ d
instance : Decidable (Kinds d) := inferInstanceAs (Decidable (_ ∨ _))

theorem kinds_enough (l : Late (fields d (placeOf d)) empty) (k : Kinds d) {R R' : Pc}
    (hR : Loc (fields d (placeOf d)) empty R R' R R') : Enough (fields d (placeOf d)) empty R R' := by
  rcases k with k | k | k | k
  · exact enough_three l k hR
  · refine (wide_twice fun v => ?_).enough
    exact Nat.le_trans (Nat.le_of_eq (sum_congr fun t ht => (kn_of_mem ht).sum)) (k v)
  · exact enough_firm ⟨k.1, k.2⟩
  · exact (wide_even fun t t' ht ht' => k t ht t' ht').enough

/-- **In one environment of these kinds nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem kinds_env (k : Kinds d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_ends l all fun hR => ⟨kinds_enough l k hR, kinds_enough l k hR.symm⟩) h

end Cleap.Trace.Obs.FieldsEnv.Nine
