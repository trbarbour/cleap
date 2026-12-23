import KicsLean.IntervalCloser
import Cleap.Tests.SolverProgress
import Cleap.Tests.EmptyLog

/-!
# Tests of the interval closer (step K3, doc/TASK-K3.md D1–D5)

* **D1** (`d1_*`): `x = 5` at radius 3. The clipped bounds cross (`lo = 5`, `hi = 4`, the upper one
  is the radius's sentinel), the store has a model, and the closer proposes nothing: the answer is
  unknown, from the box step. Crossing bounds are never a reason to close (G4).
* **D2** (`d2_*`): `x ≥ 0` and `x + 1 = 0` at radius 3. Closed by the two atoms, `[(1, 1), (0, 1)]`,
  at every radius (J1), and the driver's single leaf is `closed`.
* **D3** (`d3_*`): D2 beside constraints on a second column (`y ≤ 7`, `x - y + 3 = 0`, `y ≥ -2`).
  Closed by the same two atoms (G3).
* **D4** (`d4_*`): a contradiction that needs three atoms (`x + y ≤ 0`, `x ≥ 1`, `y ≥ 0`). The
  interval closer proposes nothing, and neither does `pairCloser` (two atoms with multipliers
  `1, ±1` do not suffice); the box enumeration leaves all 16 cells unresolved at `refFuel 3`. A
  contradiction of two atoms that are not unit bounds (`x ≤ y`, `y + 1 ≤ x`) is closed by
  `pairCloser` and not by the interval closer (`d4_pair_*`).
* **D5** (`d5_*`): the rows of REPORT-C3b (`Cleap/Tests/Prune.lean`, as in K2's Y2) under the
  reference solver at radius 4 with the interval closer. Ten rows give the same view as the old
  solver (`combSolver`), including B1, which the reference solver without a closer leaves open
  (`y2_b2_open`). Two rows (B4, B4rev) need three atoms to close (a constructor binding is a store
  atom beside the guard); the old solver closed them, the interval closer, like `pairCloser` and no
  closer, leaves one unresolved candidate. B5 needed three before step S7 (the alias was a store
  atom); since S7 the store reads the log through representatives, both of B5's atoms are on one
  column, and the interval closer closes it. No witnessed label changes, and no row loses soundness
  (a theorem for every solver).
-/

namespace Cleap.Tests.IntervalCloser

set_option synthInstance.maxSize 1024

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview wide b4rev)
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId)
open Cleap.Tests.EmptyLog (pairCloser)

/-- The verdict's kind, for pins (`Verdict` has no decidable equality). -/
def kind : Verdict → String
  | .derive _ _ => "derive"
  | .split _ _ => "split"
  | .close _ => "close"
  | .model _ => "model"
  | .unknown => "unknown"

/-! ## D1: crossing sentinels are not a refutation -/

/-- `x = 5`. -/
def x5 : List Atom := [.eq ⟨[1], -5⟩]

theorem d1_bounds_cross : (lo 3 x5 0, hi 3 x5 0, checkModel x5 [5]) = (5, 4, true) := by decide

theorem d1_no_proposal : intervalCloser x5 = none := by decide

theorem d1_unknown : kind (refSolverC intervalCloser 3 x5) = "unknown" := by decide

/-- D1 by the theorem: `x5` has a model, so no closer closes it, at any radius (J2). -/
theorem d1_never_closed (r : Nat) (c : Comb) : refSolverC intervalCloser r x5 ≠ .close c :=
  refSolverC_interval_ne_close r (ρ := envOf [5]) (checkModel_sound (by decide)) c

/-! ## D2: two atoms that contradict -/

/-- `x ≥ 0` and `x + 1 = 0`: the store of K7's constrained leaf. -/
def contra : List Atom := [.le ⟨[-1], 0⟩, .eq ⟨[1], 1⟩]

theorem d2_bounds_cross : (lo 3 contra 0, hi 3 contra 0) = (0, -1) := by decide

theorem d2_proposal : intervalCloser contra = some [(1, 1), (0, 1)] := by decide

/-- D2 at every radius, by J1. -/
theorem d2_closed (r : Nat) : refSolverC intervalCloser r contra = .close [(1, 1), (0, 1)] := by
  obtain ⟨c, hc, -, h⟩ := intervalCloser_closes (Γ := contra) (i := 1) (j := 0) (k := 0)
    (a := .eq ⟨[1], 1⟩) (b := .le ⟨[-1], 0⟩) (m := 1) (m' := 1) (u := -1) (l := 0)
    rfl rfl rfl rfl (by decide)
  rw [d2_proposal, Option.some.injEq] at hc
  rw [h r, ← hc]

theorem d2_solve : solve (refSolverC intervalCloser 3) 1 contra = [.closed] := by decide

/-! ## D3: other columns do not stop the closure -/

/-- D2 with `y ≤ 7`, `x - y + 3 = 0` and `y ≥ -2`. -/
def contra2 : List Atom :=
  [.le ⟨[0, 1], -7⟩, .le ⟨[-1], 0⟩, .eq ⟨[1, -1], 3⟩, .eq ⟨[1], 1⟩, .le ⟨[0, -1], -2⟩]

theorem d3_proposal : intervalCloser contra2 = some [(3, 1), (1, 1)] := by decide

theorem d3_closed (r : Nat) : refSolverC intervalCloser r contra2 = .close [(3, 1), (1, 1)] := by
  obtain ⟨c, hc, -, h⟩ := intervalCloser_closes (Γ := contra2) (i := 3) (j := 1) (k := 0)
    (a := .eq ⟨[1], 1⟩) (b := .le ⟨[-1], 0⟩) (m := 1) (m' := 1) (u := -1) (l := 0)
    rfl rfl rfl rfl (by decide)
  rw [d3_proposal, Option.some.injEq] at hc
  rw [h r, ← hc]

/-! ## D4: what two unit bounds cannot close -/

/-- `x + y ≤ 0`, `x ≥ 1`, `y ≥ 0`: no model, and every refutation needs all three atoms. -/
def three : List Atom := [.le ⟨[1, 1], 0⟩, .le ⟨[-1], 1⟩, .le ⟨[0, -1], 0⟩]

theorem d4_no_model_cert : checkClose three [(0, 1), (1, 1), (2, 1)] = true := by decide

theorem d4_no_proposal : (intervalCloser three, pairCloser three) = (none, none) := by decide

theorem d4_split : kind (refSolverC intervalCloser 3 three) = "split" := by decide

/-- The box enumeration at `refFuel 3` leaves every one of its 16 cells unresolved. -/
theorem d4_leaves : let ls := solve (refSolverC intervalCloser 3) (refFuel 3 three) three
    (ls.length, ls.all Leaf.isUnresolved) = (16, true) := by
  decide +kernel

/-- `x ≤ y` and `y + 1 ≤ x`: two atoms suffice, but neither is a unit bound. -/
def twoNonUnit : List Atom := [.le ⟨[1, -1], 0⟩, .le ⟨[-1, 1], 1⟩]

theorem d4_pair_closes : (intervalCloser twoNonUnit, pairCloser twoNonUnit) =
    (none, some [(0, 1), (1, 1)]) := by decide

/-! ## D5: the rows of step C3b -/

/-- The reference solver at radius 4 with the interval closer. -/
abbrev refInt : List Atom → Verdict := refSolverC intervalCloser 4

/-- The same view under the old solver and `refInt`. -/
def sameRow (S : TypingCtx) (credit slice : Nat) (t : KicsLean.N.L) (budget : Nat) : Bool :=
  pview (searchP S combSolver credit slice t budget) == pview (searchP S refInt credit slice t budget)

/-- Ten of the thirteen rows of Y2 give the old solver's view. -/
theorem d5_same :
    sameRow natCtx 0 0 b1 10 ∧ sameRow natCtx 10 5 b1 10 ∧ sameRow natCtx 40 5 b3same 10 ∧
    sameRow ctx6 40 5 b6 10 ∧ sameRow ctx6 10 5 b6 10 ∧ sameRow natCtx 0 0 b7 10 ∧
    sameRow ctx6 40 5 b8alt 10 ∧ sameRow natCtx 40 5 (.guard g1 (.atom twoX) (.hole xId)) 10 ∧
    sameRow ctx6 40 5 wide 30 ∧ sameRow natCtx 10 0 b1 10 := by
  decide +kernel

/-- B1 (`x = 0` then `x = 1`), which the reference solver without a closer leaves open, is closed. -/
theorem d5_b1_closed : pview (searchP natCtx refInt 10 5 b1 10) = ([], false, true, [], 2, 10, 2) := by
  decide +kernel

/-- The views of B4, B5 and B4rev under a solver. -/
def openRows (s : List Atom → Verdict) :=
  [pview (searchP natCtx s 10 5 b4 10), pview (searchP natCtx s 10 5 b5 10),
    pview (searchP natCtx s 40 5 b4rev 10)]

/-- B4 and B4rev need three atoms: the interval closer leaves one unresolved candidate. B5
(`x ~ y`, then `x = 0` and `y = 1`) needed three before step S7 too; since the store reads the log
through representatives (S7), both atoms are on `y`'s column, and the interval closer refutes them
at the guard (the round is exhaustive, with one node less). -/
theorem d5_open : openRows refInt =
    [([(1, true, [])], true, false, [], 3, 10, 2), ([], false, true, [], 3, 10, 2),
      ([(1, true, [])], true, false, [], 3, 40, 3)] := by
  decide +kernel

/-- The old solver closed them, with every combination of signs over the whole store. -/
theorem d5_open_comb : openRows combSolver =
    [([], false, true, [], 2, 5, 1), ([], false, true, [], 3, 10, 2), ([], false, true, [], 2, 10, 2)] := by
  decide +kernel

/-- `pairCloser` does no better on them. -/
theorem d5_open_pair : openRows (refSolverC pairCloser 4) = openRows refInt := by
  decide +kernel

/-- Without a closer the reference solver leaves all three open (B5 too: two contradicting bounds
on one column need a closer). -/
theorem d5_open_none : openRows (refSolver 4) =
    [([(1, true, [])], true, false, [], 3, 10, 2), ([(2, true, [])], true, false, [], 4, 10, 3),
      ([(1, true, [])], true, false, [], 3, 40, 3)] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.IntervalCloser.d2_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d2_closed
/-- info: 'Cleap.Tests.IntervalCloser.d1_never_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d1_never_closed

/-! ## The axioms of the converted files (pinned)

Moved from `KicsLean.IntervalCloser`: `#print axioms` is refused in a file with a `module` header (step I18). -/

/-- info: 'KicsLean.Linear.intervalCloser_closes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.intervalCloser_closes
/-- info: 'KicsLean.Linear.refSolverC_ne_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.refSolverC_ne_close
/-- info: 'KicsLean.Linear.refSolverC_interval_of_models' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Linear.refSolverC_interval_of_models

end Cleap.Tests.IntervalCloser
