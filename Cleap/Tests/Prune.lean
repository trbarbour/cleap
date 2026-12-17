import Cleap.Tests.Branch
import KicsLean.BranchPrune

/-!
# Tests of the pruned search (step C3b)

The terms of `Cleap.Tests.Branch` under `searchP`, with `combSolver`. Each row shows, per
candidate, the log length, whether unresolved and the model; then `undecided`, exhaustive, refused
keys, nodes, fuel spent and solver calls.

* With enough credit, the same witnessed values as `searchB` (B3, B6, B8, B9).
* B2 is pruned at the guard: no candidate, exhaustive, two nodes where `searchB` visits three.
* B1 with credit 0 keeps one unresolved candidate; B7 with credit 0 is exhaustive and empty.
* A contradiction ahead of a wide choice: two nodes where `searchB` visits eleven.
* An atom guard ahead of the binding that closes it (B4 in the other order) is pruned at the
  binding's child.
* Credit policy: with share equal to the slice, a leaf has nothing left (`b6_starved`).
* Every row spends at most its credit (`searchP_spent_le` proves it; the rows show it).
-/

namespace Cleap.Tests.Prune

-- The seven-part rows need a larger instance search for their decidable equality.
set_option synthInstance.maxSize 256

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId yId)

/-- What a pruned result shows. -/
def pview (r : PSearchResult KicsLean.N.L) :
    List (Nat × Bool × List Int) × Bool × Bool × List Refusal × Nat × Nat × Nat :=
  (r.candidates.map fun c => (c.answer.branch.log.length, c.label.isUnresolved,
      match c.label with | .witnessed m => m | .unresolved => []),
    r.flags.undecided, r.exhaustive, r.refused, r.nodes, r.spent, r.calls)

/-- B1 with no credit: one unresolved candidate, as in `searchB`. -/
theorem p_b1 : pview (searchP natCtx combSolver 0 0 b1 10) =
    ([(2, true, [])], true, false, [], 3, 0, 1) := by
  decide +kernel

/-- B2: refuted at the second guard; exhaustive and empty with one node less than `searchB`. -/
theorem p_b2 : pview (searchP natCtx combSolver 10 5 b1 10) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

theorem p_b2_fewer : (searchP natCtx combSolver 10 5 b1 10).nodes <
    (searchB natCtx combSolver 10 b1 10).nodes := by
  decide +kernel

theorem p_b3 : pview (searchP natCtx combSolver 40 5 b3same 10) =
    ([(1, false, [0])], false, true, [], 2, 40, 2) := by
  decide +kernel

theorem p_b4 : pview (searchP natCtx combSolver 10 5 b4 10) = ([], false, true, [], 2, 5, 1) := by
  decide +kernel

theorem p_b5 : pview (searchP natCtx combSolver 10 5 b5 10) = ([], false, true, [], 3, 10, 2) := by
  decide +kernel

/-- B6 with enough credit: both tagged candidates witnessed, as in `searchB`. -/
theorem p_b6 : pview (searchP ctx6 combSolver 40 5 b6 10) =
    ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 40, 4) := by
  decide +kernel

/-- B6 with a credit the guard checks use up: the leaves have nothing left, so both candidates
are unresolved. The theorems hold; the credit policy is a choice (doc/reports/REPORT-C3b.md). -/
theorem b6_starved : pview (searchP ctx6 combSolver 10 5 b6 10) =
    ([(1, true, []), (1, true, [])], true, false, [], 5, 10, 4) := by
  decide +kernel

theorem p_b7 : pview (searchP natCtx combSolver 0 0 b7 10) = ([], false, true, [], 2, 0, 0) := by
  decide +kernel

theorem p_b8 : pview (searchP ctx6 combSolver 40 5 b8alt 10) =
    ([(0, false, [])], false, true, [], 2, 0, 0) := by
  decide +kernel

theorem p_b9 : pview (searchP natCtx combSolver 40 5 (.guard g1 (.atom twoX) (.hole xId)) 10) =
    ([(1, false, [1])], false, true, [], 2, 40, 2) := by
  decide +kernel

/-- A contradiction ahead of a choice of eight. -/
def wide : KicsLean.N.L :=
  .guard g1 (.atom (eqC xId 0)) (.guard g2 (.atom (eqC xId 1))
    (.choice c6 [0, 0, 0, 0, 0, 0, 0, 0] fun _ => .zero))

theorem p_wide : pview (searchP ctx6 combSolver 40 5 wide 30) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

theorem p_wide_nodes : (searchB ctx6 combSolver 40 wide 30).nodes = 11 := by
  decide +kernel

/-- B4's guards in the other order: the atom first, then the binding that closes it. -/
def b4rev : KicsLean.N.L := .guard g1 (.atom (eqC xId 0))
  (.guard g0 (.bind [(xId, .ctor 1 1), (.arg 0 xId, .alias yId)]) (.hole xId))

/-- Pruned at the binding's child: two nodes, where `searchB` visits three. -/
theorem p_b4rev : pview (searchP natCtx combSolver 40 5 b4rev 10) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

theorem p_b4rev_nodes : (searchB natCtx combSolver 40 b4rev 10).nodes = 3 := by
  decide +kernel

/-- A zero slice checks nothing at guards: B1 with credit 10 is left to the leaf, which closes it
there. -/
theorem p_slice_zero : pview (searchP natCtx combSolver 10 0 b1 10) =
    ([], false, true, [], 3, 10, 1) := by
  decide +kernel

end Cleap.Tests.Prune
