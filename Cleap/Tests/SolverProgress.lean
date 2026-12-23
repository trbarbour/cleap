import Cleap.Tests.ResourceContracts
import KicsLean.RefSolver

/-!
# Tests of solver progress (step K2, parts A0 and A1, doc/TASK-K2.md)

* **H1 (A0).** The test solver `combSolver` fails `Progress`: on the satisfiable store `x = 4` its
  box tries `0..3`, then closures, and it answers unknown, so the driver leaves the store
  unresolved at every budget (`solve_x4`, `not_progress`). Pinned beside the unknown-solver
  control of step K1 (`Cleap.Tests.ResourceContracts`, K5).
* **Y1 (A1).** The reference solver on `x = 4`, `x = -3`, and a store with two columns whose only
  model `(5, 4)` lies outside the old box: a checked model at the radius and fuel the staged law
  predicts (`refFuel`), none one radius below. In a round, a guard `x = 4` is witnessed under
  `refSolver 4` once the leaf keeps `refFuel` (credit `slice + refFuel`), and stays unresolved
  under `combSolver` at any credit tried.
* **Y2 (A1).** Every row of `Cleap/Tests/Prune.lean` (REPORT-C3b) gives the same view under the old
  solver and under the reference solver with the old solver's closures as its closer; without a
  closer, rows the old solver closed stay unresolved (`y2_b2_open`).
-/

namespace Cleap.Tests.SolverProgress

set_option synthInstance.maxSize 256

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview wide b4rev)
open Cleap.Tests.ExactStore (natCtx combSolver signs)
open Cleap.Tests.Constrained (xId)

/-! ## H1: the test solver fails `Progress` -/

/-- The store `x = 4`. -/
def x4 : List Atom := [.eq ⟨[1], -4⟩]

theorem x4_sat : ∃ ρ, Models ρ x4 := ⟨envOf [4], checkModel_sound (by decide)⟩

theorem comb_unknown : combSolver x4 = .unknown := rfl

theorem solve_x4 : ∀ f, (solve combSolver f x4).findSome? Leaf.modelOf = none := fun f => by
  rw [solve_of_unknown comb_unknown]; rfl

/-- **H1.** -/
theorem not_progress : ¬ Progress combSolver := by
  intro hP
  obtain ⟨f₀, hf⟩ := hP _ x4_sat
  obtain ⟨m, hm⟩ := hf f₀ (Nat.le_refl _)
  rw [solve_x4] at hm
  cases hm

/-! ## Y1: the reference solver -/

/-- The store `x = -3`. -/
def xm3 : List Atom := [.eq ⟨[1], 3⟩]

/-- `x + y = 9` and `x - y = 1`: the only model is `(5, 4)`. -/
def two : List Atom := [.eq ⟨[1, 1], -9⟩, .eq ⟨[1, -1], -1⟩]

/-- The model the driver returns, if any. -/
def found (r f : Nat) (Γ : List Atom) : Option (List Int) := (solve (refSolver r) f Γ).findSome? Leaf.modelOf

theorem y1_fuel : refFuel 4 x4 = 22 ∧ refFuel 3 xm3 = 18 ∧ refFuel 5 two = 338 := by decide

theorem y1_x4 : found 4 22 x4 = some [4] ∧ found 3 1000 x4 = none := by decide +kernel

theorem y1_xm3 : found 3 18 xm3 = some [-3] ∧ found 2 1000 xm3 = none := by decide +kernel

theorem y1_two : found 5 338 two = some [5, 4] ∧ found 4 1000 two = none ∧ found 3 1000 two = none := by
  decide +kernel

/-- The staged law at every larger fuel. -/
theorem y1_two_staged : ∀ f, 338 ≤ f → ∃ m, found 5 f two = some m := fun f hf =>
  refSolver_staged (r := 5) (Γ := two) (ρ := envOf [5, 4]) (checkModel_sound (by decide))
    (by decide) f (by rw [y1_fuel.2.2]; exact hf)

/-- A guard `2x = 8` on a number: the coefficient 2 states no bound, so the solver enumerates
`x` from the store's own `x ≥ 0`. -/
def g8 : KicsLean.N.L := .guard g0 (.atom ⟨[(xId, 2)], -8, .eq⟩) (.hole xId)

/-- At slice 5 the leaf keeps `credit - 5`. The staged law predicts leaf fuel `refFuel 4 = 22`,
so credit 27; the store's `x ≥ 0` leaves 6 cells, `2 * 6 - 1 = 11` calls, and the first witnessing
credit is 15 (leaf fuel 10: the model is the last point but one). -/
theorem y1_round_predicted :
    pview (searchP natCtx (refSolver 4) 27 5 g8 10) = ([(1, false, [4])], false, true, [], 2, 27, 2) := by
  decide +kernel

theorem y1_round_least :
    pview (searchP natCtx (refSolver 4) 15 5 g8 10) = ([(1, false, [4])], false, true, [], 2, 15, 2) := by
  decide +kernel

theorem y1_round_below_least :
    pview (searchP natCtx (refSolver 4) 14 5 g8 10) = ([(1, true, [])], true, false, [], 2, 14, 2) := by
  decide +kernel

/-- One radius below, and the test solver, at any credit tried: unresolved. -/
theorem y1_round_below :
    pview (searchP natCtx (refSolver 3) 1000 5 g8 10) = ([(1, true, [])], true, false, [], 2, 1000, 2) := by
  decide +kernel

theorem y1_round_comb :
    pview (searchP natCtx combSolver 1000 5 g8 10) = ([(1, true, [])], true, false, [], 2, 1000, 2) := by
  decide +kernel

/-! ## Y2: the rows of step C3b with the reference solver

`refSolver` claims no refutation (W3): on a store with no model inside the radius it leaves cells
unknown. With a closer (here the sign combinations of the test solver), `refSolverC` decides
every row of `Cleap/Tests/Prune.lean` as the old solver did, with the same calls and fuel. Without
one, the rows the old solver closed stay unresolved: no row loses soundness, which is a theorem for
every solver, but those rows are no longer exhaustive. -/

/-- The test solver's closures, as a closer. -/
def combCloser (Γ : List Atom) : Option Comb :=
  ((signs Γ.length).map fun v => (List.range Γ.length).zip v).find? (checkClose Γ ·)

/-- The reference solver at radius 4 with the test solver's closures. -/
abbrev refComb : List Atom → Verdict := refSolverC combCloser 4

/-- The same view under the old solver and `refComb`. -/
def sameRow (S : TypingCtx) (credit slice : Nat) (t : KicsLean.N.L) (budget : Nat) : Bool :=
  pview (searchP S combSolver credit slice t budget) == pview (searchP S refComb credit slice t budget)

theorem y2_rows :
    sameRow natCtx 0 0 b1 10 ∧ sameRow natCtx 10 5 b1 10 ∧ sameRow natCtx 40 5 b3same 10 ∧
    sameRow natCtx 10 5 b4 10 ∧ sameRow natCtx 10 5 b5 10 ∧ sameRow ctx6 40 5 b6 10 ∧
    sameRow ctx6 10 5 b6 10 ∧ sameRow natCtx 0 0 b7 10 ∧ sameRow ctx6 40 5 b8alt 10 ∧
    sameRow natCtx 40 5 (.guard g1 (.atom twoX) (.hole xId)) 10 ∧ sameRow ctx6 40 5 wide 30 ∧
    sameRow natCtx 40 5 b4rev 10 ∧ sameRow natCtx 10 0 b1 10 := by
  decide +kernel

/-- Without a closer, B2 (`x = 0` then `x = 1`) is no longer closed: one unresolved candidate. -/
theorem y2_b2_open :
    pview (searchP natCtx (refSolver 4) 10 5 b1 10) = ([(2, true, [])], true, false, [], 3, 10, 3) := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.SolverProgress.not_progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_progress

/-! ## The axioms of the converted files (pinned)

Moved from `KicsLean.RefSolver`: `#print axioms` is refused in a file with a `module` header (step I18). -/

/-- info: 'KicsLean.Linear.refSolver_staged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.refSolver_staged
/-- info: 'KicsLean.Linear.refSolverC_staged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.refSolverC_staged
/-- info: 'KicsLean.Linear.refSolverC_not_progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.refSolverC_not_progress

end Cleap.Tests.SolverProgress
