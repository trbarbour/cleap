import Cleap.Bridge.REP113Programs
import Cleap.Tests.REP103Shared

/-!
# Cleap.Tests.REP113Two: nine tests where `x₂` needs two choices or more (step REP113)

Brief REP113 of the work packages after #1033 (#1147); results in doc/reports/REPORT-REP113.md. All choices of the
environments and all tosses of the pieces are at the place `1`, so a client can't tell them apart.

* **`kinds_decide`**: nine tests decide every client if the environment is of one of four kinds (`Kinds`).
* **`Rest`** is what is still open, and `rest_iff` says so.
* Examples: `bend`, the smallest environment that step REP103 left open, and one of each other new kind.
* Controls: a pair that only `yy` tells apart, with a client that shows it. `fork` and `swapped` are still open.
-/

namespace Cleap.Tests.REP113Two

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Once₂ Even₂ Three₂ Twice₂ Firm₂ Kinds word kinds_env)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide
open Cleap.Tests.REP87Mutual
open Cleap.Tests.REP103Shared

section Decide

variable {d d' : Tm [] Bits} {e e' : Piece}

/-- **Nine tests decide every client of either kind in these environments.** There is no condition on the pieces. -/
theorem kinds_decide (k : Kinds d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := kinds_env k (in_one h)
  decide_of h hy hby

theorem kinds_same (k : Kinds d) (h : passes d e e' = true) : Same₂ d d e e' :=
  kinds_decide k fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

/-- The case of step REP103 is part of the first kind. -/
theorem once_three (o : Once₂ d) : Three₂ d := Nat.le_succ_of_le o

end Decide

/-! ## What is left -/

/-- **The lemma that is still open**, for environments of none of these kinds. -/
def Rest : Prop := ∀ (d : Tm [] Bits) (e e' : Piece), ¬ Settled d e e' → ¬ Kinds d →
  (∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) →
  Same d d e e' [r] ∧ Same d d e e' [b, r]

theorem rest_iff : Rest ↔
    ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ w ∈ nine, Same d d' e e' w) → Same₂ d d' e e' := by
  refine Iff.trans ⟨fun l d e e' n _ _ h => ?_, fun sh d e e' n k h => ?_⟩ left_iff
  · by_cases k : Kinds d
    · exact kinds_env k h
    · exact l d e e' n k h
  · exact sh d e e' n (fun o => k (.inl (once_three o))) (fun v => k (.inr (.inr (.inr v)))) h

/-! ## Examples -/

/-- The draws of an environment with four shared draws, the first one first. -/
abbrev with₄ (d₁ d₂ : Tm [.shared .bit, .shared .bit, .shared .bit, .shared .bit] .bit) : Tm [] Bits :=
  .letS toss (.letS toss (.letS toss (.letS toss (.pair d₁ d₂))))
abbrev k₁ : Tm [.shared .bit, .shared .bit, .shared .bit, .shared .bit] .bit := .var (.there (.there (.there .here)))
abbrev k₂ : Tm [.shared .bit, .shared .bit, .shared .bit, .shared .bit] .bit := .var (.there (.there .here))
abbrev k₃ : Tm [.shared .bit, .shared .bit, .shared .bit, .shared .bit] .bit := .var (.there .here)
abbrev k₄ : Tm [.shared .bit, .shared .bit, .shared .bit, .shared .bit] .bit := .var .here

/-- **`bend` is settled**: `x₂` has three runs. -/
theorem bend_three : Three₂ bend ∧ ¬ Once₂ bend ∧ ¬ Even₂ bend ∧ ¬ Twice₂ bend ∧ ¬ Firm₂ bend := by decide +kernel

/-- Two pieces that toss before, between and after their reads. -/
theorem bend_shared : Same₂ bend bend left₁ right₁ := kinds_same (.inl bend_three.1) (by decide +kernel)

/-- **An importing client** that runs the piece three times, and reads both fields in between. -/
theorem bend_thrice : Agree (.letS bend (.letN left₁ thrice)) (.letS bend (.letN right₁ thrice)) := bend_shared.2 thrice

/-- `x₂` waits for two draws and shows the second one. `x₁` waits for them and, if the first is `false`, for one
more. -/
abbrev pairs₄ : Tm [] Bits := with₄ (.ite k₁ (thenDo k₂ k₃) (waits k₂)) (thenDo k₁ k₂)

theorem pairs₄_twice : Twice₂ pairs₄ ∧ ¬ Three₂ pairs₄ ∧ ¬ Even₂ pairs₄ := by decide +kernel
theorem pairs₄_shared : Same₂ pairs₄ pairs₄ left₂ right₂ :=
  kinds_same (.inr (.inl pairs₄_twice.1)) (by decide +kernel)

/-- `x₂` waits for up to three draws, and shows `false` only in the last run. `x₁` waits for the same draws, and for
one more if the first is `false`. -/
abbrev last₄ : Tm [] Bits := with₄ (.ite k₁ (waits k₄) (.ite k₂ (.lit true) (waits k₃)))
  (.ite k₁ (.lit true) (.ite k₂ (.lit true) (.ite k₃ (.lit true) (.lit false))))

theorem last₄_firm : Firm₂ last₄ ∧ ¬ Three₂ last₄ ∧ ¬ Twice₂ last₄ ∧ ¬ Even₂ last₄ := by decide +kernel
theorem last₄_shared : Same₂ last₄ last₄ left₂ right₂ :=
  kinds_same (.inr (.inr (.inl last₄_firm.1))) (by decide +kernel)

/-! ## Controls -/

/-- **All 34 tests on the pair that step REP103 found for `bend`.** Of the nine only `yy` tells the two apart. So do
`y`, `y2`, `y2y` and `yy2`, which the nine leave out. -/
theorem bend_all : (candidates.filter fun w => !same bend bend (thenDo toss (.lit false))
    (thenDo x₂ (thenDo toss (.lit false))) w) = [[r], [r, b], [r, b, s], [r, s], [r, s, b]] := by
  decide +kernel

/-- **A client that tells them apart**: it runs the piece twice. -/
theorem bend_client : ¬ Agree (.letS (runs bend (thenDo toss (.lit false))) (tup r [s]))
    (.letS (runs bend (thenDo x₂ (thenDo toss (.lit false)))) (tup r [s])) := fun h => by
  have := same_iff.mpr (same_client.mp h)
  revert this; decide +kernel

/-- **Still open: four runs that show one value.** As `bend`, and `x₂` waits for a second draw on either side. -/
abbrev fork : Tm [] Bits := with₄ (.ite k₁ (thenDo k₂ (waits k₃)) (waits k₂)) (.ite k₁ (waits k₂) (waits k₂))
theorem fork_open : ¬ Kinds fork := by decide +kernel

/-- **Still open: one value three times, and another order after `x₁`.** `x₂` reads the first draw and then the second
one, `x₁` the second one first. -/
abbrev swapped : Tm [] Bits := with₄ (.ite k₂ (.ite k₁ (waits k₃) (.lit true)) (waits k₁))
  (.ite k₁ (.ite k₂ (.lit false) (.lit false)) (.ite k₂ (.lit true) (.lit false)))
theorem swapped_open : ¬ Kinds swapped := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.nine_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.nine_ends
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.enough_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.enough_three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.enough_firm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.enough_firm
/-- info: 'Cleap.Tests.REP113Two.kinds_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kinds_decide
/-- info: 'Cleap.Tests.REP113Two.rest_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rest_iff
/-- info: 'Cleap.Tests.REP113Two.bend_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bend_shared

end Cleap.Tests.REP113Two
