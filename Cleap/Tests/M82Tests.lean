import Cleap.Bridge.M67Miss

/-!
# Cleap.Tests.M82Tests: the search by cases before and after the change (step M82)

doc/reports/REPORT-M82.md. `refute?` left out four trials for numbers. The definition as it was is kept here, and each caller's answer is proved to be the same with either.
-/

namespace Cleap.Tests.M82Tests

open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint

/-- `refute?` as steps M9 to M67 had it, with the trials. -/
def refuteTrials (n : Nat) (gs : List Con) : Option (List Step) :=
  if shares gs then
    match searchFrom n gs with
    | .refuted (.split i second :: ss) => some (.split i second :: ss)
    | _ => none
  else none

/-- **The same tree, or none**, for all guards. -/
theorem same (n : Nat) (gs : List Con) : refute? n gs = refuteTrials n gs := by
  unfold refuteTrials refute?
  split
  · cases h : search gs points [List.replicate n 0] with
    | refuted ss =>
      rw [show searchFrom n gs = .refuted ss from searchLast_refuted.mpr h]
      cases ss with
      | nil => rfl
      | cons s _ => cases s <;> rfl
    | found _ | undecided _ _ =>
      dsimp only
      split
      · rename_i hs
        rw [show search gs points [List.replicate n 0] = _ from searchLast_refuted.mp hs] at h; cases h
      · rfl
  · rfl

/-- The first caller: the guards of a request for any result. -/
theorem same_tree {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) :
    tree? ρ e = refuteTrials (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 := same _ _

/-- The second caller: with the equation of a requested value. -/
theorem same_valueTree {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) :
    valueTree? ρ e v = if (valueCons ρ e v).isEmpty then none else refuteTrials (valueSystem ρ e v).1 (valueSystem ρ e v).2 := by
  unfold valueTree?; rw [same]

/-- info: 'Cleap.Tests.M82Tests.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms same
/-- info: 'Cleap.Tests.M82Tests.same_tree' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_tree
/-- info: 'Cleap.Tests.M82Tests.same_valueTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_valueTree

end Cleap.Tests.M82Tests
