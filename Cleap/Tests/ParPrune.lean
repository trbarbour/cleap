import Cleap.Tests.Prune
import KicsLean.BranchPar

/-!
# Tests of the parallel pruned round (step C3c, part 2)

`parP` on the terms of `Cleap.Tests.Branch`, with `combSolver` and slice 5, shown as `pview`.

* B6 forked at depth 1 under both completion orders: the same candidates as `searchP`, in another
  order; the same flags, nodes, fuel spent and calls. Fork depths 0 and 2 agree too.
* Credit rides in the nodes: each of B6's two workers starts with half the credit (20 each).
* A worker with no share cuts at once: B6 with node budget 2 is budget-cut, never silently
  short.
* Starvation (L19): a term whose left subtree is deeper is exhaustive under `searchP` with five
  nodes, but the even split of the node budget cuts the parallel round; six nodes suffice.
* Pruning still works across the fork: the contradiction ahead of a wide choice costs two nodes
  at every fork depth.
* The version with tasks gives the model's result (`parPTasks_eq` proves it; a row shows it).
-/

namespace Cleap.Tests.ParPrune

-- The seven-part rows need a larger instance search for their decidable equality.
set_option synthInstance.maxSize 256

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview wide)
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId)

/-- B6 forked at depth 1, workers in order. -/
theorem q_b6 : pview (parP ctx6 combSolver 5 40 b6 1 10 .inOrder) =
    ([(1, false, [1]), (1, false, [0])], false, true, [], 5, 40, 4) := by
  decide +kernel

/-- Workers in reverse order: the candidates come in the other order, all else equal. -/
theorem q_b6_rev : pview (parP ctx6 combSolver 5 40 b6 1 10 .reversed) =
    ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 40, 4) := by
  decide +kernel

/-- The sequential round, for comparison. -/
theorem q_b6_seq : pview (searchP ctx6 combSolver 40 5 b6 10) =
    ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 40, 4) := by
  decide +kernel

/-- Fork depths 0 and 2. -/
theorem q_b6_d0 : pview (parP ctx6 combSolver 5 40 b6 0 10 .inOrder) =
    ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 40, 4) := by
  decide +kernel

theorem q_b6_d2 : pview (parP ctx6 combSolver 5 40 b6 2 10 .inOrder) =
    ([(1, false, [1]), (1, false, [0])], false, true, [], 5, 40, 4) := by
  decide +kernel

/-- The frontier at depth 1 carries the credit, split between B6's two children. -/
theorem q_b6_credit : (pprefix ctx6 combSolver 5 b6 40 1 10).1.map (·.2) = [20, 20] := by
  decide +kernel

/-- Node budget 2: the prefix takes one node, one worker gets the other, the second none and
cuts. -/
theorem q_b6_cut : pview (parP ctx6 combSolver 5 40 b6 1 2 .inOrder) =
    ([], false, false, [], 2, 5, 1) := by
  decide +kernel

/-- A choice whose left subtree is deeper than its right. -/
def lop : KicsLean.N.L := .choice c6 [0, 0] fun k =>
  if k = 0 then .guard g1 (.atom (eqC xId 0)) (.guard g2 (.atom (eqC xId 0)) .zero) else .zero

theorem q_lop_seq : pview (searchP ctx6 combSolver 40 5 lop 5) =
    ([(0, false, []), (2, false, [0])], false, true, [], 5, 20, 3) := by
  decide +kernel

/-- **Starvation**: the even split gives the deeper side two nodes, too few; the round is cut,
not wrong. -/
theorem q_lop_starved : pview (parP ctx6 combSolver 5 40 lop 1 5 .inOrder) =
    ([(0, false, [])], false, false, [], 4, 10, 2) := by
  decide +kernel

theorem q_lop_six : pview (parP ctx6 combSolver 5 40 lop 1 6 .inOrder) =
    ([(0, false, []), (2, false, [0])], false, true, [], 5, 20, 3) := by
  decide +kernel

/-- Pruning ahead of the wide choice, at fork depths 1 and 3. -/
theorem q_wide : pview (parP ctx6 combSolver 5 40 wide 1 30 .inOrder) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

theorem q_wide_d3 : pview (parP ctx6 combSolver 5 40 wide 3 30 .inOrder) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

/-- B1 with and without credit, forked. -/
theorem q_b1 : pview (parP natCtx combSolver 5 10 b1 1 10 .inOrder) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

theorem q_b1_none : pview (parP natCtx combSolver 5 0 b1 1 10 .inOrder) =
    ([(2, true, [])], true, false, [], 3, 0, 1) := by
  decide +kernel

-- The version with tasks, run: the model's row.
/-- info: ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 40, 4) -/
#guard_msgs in #eval pview (parPTasks ctx6 combSolver 5 40 b6 1 10 .reversed)

end Cleap.Tests.ParPrune
