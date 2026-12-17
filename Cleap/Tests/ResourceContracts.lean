import Cleap.Tests.ParPrune
import Cleap.Tests.ParallelTasks
import KicsLean.BranchParTasks
import KicsLean.SolverProgress

/-!
# Tests of the resource contracts (step K1, doc/TASK-K1.md)

* **K1.0 / K6.** A round makes a solver call with no fuel: B1 at credit 0 calls the solver once
  at its leaf and spends nothing (`k6_call_no_fuel`); the call account bounds the calls by the
  charged children plus the answers with a log (`searchP_calls_le`).
* **P3.** A chain of three guards on one unknown, one child per level: the first credit that
  witnesses the leaf, and the credit K3 predicts from the solver's threshold there, are pinned;
  the prediction is at or after the first witnessing credit.
* **P4.** Task limits `k = 0, 1, 2` and more than the workers, for the binding round (`t3`) and
  the pruned round (B6): results equal the model, task counts `0, 1, ≤ 2, ≤ workers`.
* **P5.** The chunked pruned round under both completion orders gives the model's result.
* **K5.** Under the unknown solver B6's candidates are unresolved at every credit tried, while
  the atom-free B8 answer is still witnessed.
-/

namespace Cleap.Tests.ResourceContracts

set_option synthInstance.maxSize 256

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview)
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId)
open Cleap.Tests.Parallel (t3 summary)

/-! ## K1.0 / K6 -/

/-- A leaf call with no fuel: one call, nothing spent. -/
theorem k6_call_no_fuel :
    (searchP natCtx combSolver 0 0 b1 10).calls = 1 ∧ (searchP natCtx combSolver 0 0 b1 10).spent = 0 := by
  decide +kernel

/-! ## P3: a deep path with a guard at every level -/

/-- Three guards on `x`, each satisfiable together (`x = 0` three times). -/
def chain3 : KicsLean.N.L :=
  .guard g0 (.atom (eqC xId 0)) (.guard g1 (.atom (eqC xId 0)) (.guard g2 (.atom (eqC xId 0)) (.hole xId)))

/-- The leaf's fuel at credit `c` with slice 5 (the answer's remaining credit). -/
def leafFuelAt (c : Nat) : List Nat := (pbfs natCtx combSolver 5 chain3 c 10).answers.map (·.2)

/-- With slice 5 the three charges take 15; the leaf keeps the rest. -/
theorem p3_leaf : leafFuelAt 16 = [1] ∧ leafFuelAt 20 = [5] := by decide +kernel

/-- The solver's threshold at this leaf is 1: leaf fuel 0 leaves it unresolved, 1 witnesses it. -/
theorem p3_unresolved : pview (searchP natCtx combSolver 15 5 chain3 10) =
    ([(3, true, [])], true, false, [], 4, 15, 4) := by
  decide +kernel

theorem p3_witnessed : pview (searchP natCtx combSolver 16 5 chain3 10) =
    ([(3, false, [0])], false, true, [], 4, 16, 4) := by
  decide +kernel

/-- K3's prediction for this path (depth 3, one child per level, 3 charges, threshold 1):
credit `(1 + 3 * 5) * 1 ^ 3 = 16`, the first witnessing credit, so the bound is tight here. -/
theorem p3_prediction : (1 + 3 * 5) * 1 ^ 3 = 16 := rfl

/-! ## P4, P5: task limits -/

/-- The binding round: tasks 0, 1, 2 and 4 (four live workers) for limits 0, 1, 2 and 8. -/
theorem p4_binding :
    taskCount t3 2 100 0 = 0 ∧ taskCount t3 2 100 1 = 1 ∧ taskCount t3 2 100 2 = 2 ∧
    taskCount t3 2 100 8 = 4 ∧
    summary (parRoundChunked t3 2 100 0 Schedule.inOrder) = summary (parRound t3 2 100 Schedule.inOrder) := by
  decide +kernel

/-- The pruned round on B6 forked at depth 1 (two workers): tasks 0, 1, 2, 2. -/
theorem p4_pruned :
    pTaskCount ctx6 combSolver 5 40 b6 1 10 0 = 0 ∧ pTaskCount ctx6 combSolver 5 40 b6 1 10 1 = 1 ∧
    pTaskCount ctx6 combSolver 5 40 b6 1 10 2 = 2 ∧ pTaskCount ctx6 combSolver 5 40 b6 1 10 8 = 2 := by
  decide +kernel

/-- The chunked pruned round is the model's, for every limit and both orders. -/
theorem p5_k0 : pview (parPChunked ctx6 combSolver 5 40 b6 1 10 0 .inOrder) =
    pview (parP ctx6 combSolver 5 40 b6 1 10 .inOrder) := by
  decide +kernel

theorem p5_k1_rev : pview (parPChunked ctx6 combSolver 5 40 b6 1 10 1 .reversed) =
    pview (parP ctx6 combSolver 5 40 b6 1 10 .reversed) := by
  decide +kernel

theorem p5_k8_rev : pview (parPChunked ctx6 combSolver 5 40 b6 1 10 8 .reversed) =
    pview (parP ctx6 combSolver 5 40 b6 1 10 .reversed) := by
  decide +kernel

-- Real tasks, as `#guard` runs them.
#guard pview (parPChunked ctx6 combSolver 5 40 b6 1 10 2 .inOrder) =
  pview (parP ctx6 combSolver 5 40 b6 1 10 .inOrder)

/-! ## K5: the unknown solver -/

theorem k5_b6 : pview (searchP ctx6 unknownSolver 40 5 b6 10) =
    ([(1, true, []), (1, true, [])], true, false, [], 5, 40, 4) := by
  decide +kernel

theorem k5_b6_more : pview (searchP ctx6 unknownSolver 1000 5 b6 10) =
    ([(1, true, []), (1, true, [])], true, false, [], 5, 1000, 4) := by
  decide +kernel

theorem k5_atomFree : pview (searchP ctx6 unknownSolver 40 5 b8alt 10) = ([(0, false, [])], false, true, [], 2, 0, 0) := by
  decide +kernel

end Cleap.Tests.ResourceContracts
