import Cleap.Bridge.M67Miss

/-!
# Cleap.Tests.M82Tests: every caller of the search by cases gets the same without the trials (step M82)

doc/reports/REPORT-M82.md. `refute?` tries numbers four times where it finds no tree of cases, and `refuteOnly` doesn't. `M67Miss.refuteOnly_eq` says that they agree. Here that is put to
the two callers, for every environment, term and value. So the change in `scripts/m67/shorter.patch` can't change an answer.
-/

namespace Cleap.Tests.M82Tests

open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M67Miss (refuteOnly refuteOnly_eq)

/-- The first caller: the guards of a request for any result. -/
theorem same_tree {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : tree? ρ e = refuteOnly (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 :=
  (refuteOnly_eq _ _).symm

/-- The second caller: with the equation of a requested value. -/
theorem same_valueTree {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) :
    valueTree? ρ e v = if (valueCons ρ e v).isEmpty then none else refuteOnly (valueSystem ρ e v).1 (valueSystem ρ e v).2 := by
  unfold valueTree?; rw [refuteOnly_eq]

/-- info: 'Cleap.Tests.M82Tests.same_tree' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_tree
/-- info: 'Cleap.Tests.M82Tests.same_valueTree' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_valueTree

end Cleap.Tests.M82Tests
