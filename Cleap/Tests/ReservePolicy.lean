import Cleap.Tests.Prune
import Cleap.Tests.ResourceContracts
import KicsLean.BranchReserve

/-!
# The leaf reserve against the slice policy (step K1.3: P1, P2)

Each row runs `searchP` on a benchmark of REPORT-C3b under the slice policy (slice 5) and under
the reserve policy (slice 5, reserve 1), and pins `pview`: per candidate the log length,
whether unresolved and the model; then `undecided`, exhaustive, refused keys, nodes, fuel spent
and solver calls. Soundness and the work account hold under both (`searchP_sound`,
`searchP_spent_le`, K7 in `KicsLean.BranchReserve`).

* P1: `b6` at credit 10 is starved under the slice (`b6_starved`) and witnessed under the
  reserve at the same credit (`p1_b6_reserve`). The least credit that witnesses both candidates
  is 11 (one of them) and 40 (both, of the rows pinned in `Prune`) under the slice, and 2 under
  the reserve (`p1_least`).
* P2: on the rows of `Prune` at their credits the reserve witnesses and refutes the same
  candidates; it spends one unit less where a guard check took the whole slice (`b2`, `b5`).
* The cost: below the second of two guards the reserve can leave a share too small to check.
  `wide` at credit 6 is refuted in 2 nodes under the slice and left with 7 unresolved candidates
  in 11 nodes under the reserve (`p2_wide6`); `b1` at credit 6 is pruned one level later
  (`p2_b1_6`). Neither policy dominates, so the slice stays the default and the reserve is
  selected by passing `FeePolicy.reserve` (C6).
-/

namespace Cleap.Tests.ReservePolicy

set_option synthInstance.maxSize 256

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.Prune
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId)

/-- The reserve policy of the comparison: slice 5, one unit kept for the leaf. -/
abbrev res : FeePolicy := FeePolicy.reserve 5 1

/-! ## P1 -/

/-- **P1**: `b6` at credit 10, starved under the slice, is witnessed under the reserve. -/
theorem p1_b6_reserve : pview (searchP ctx6 combSolver 10 res b6 10) =
    ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 10, 4) := by
  decide +kernel

/-- Which `b6` candidates are unresolved, per credit, under the slice and under the reserve. -/
def unresolvedAt (c : Nat) : List Bool × List Bool :=
  ((pview (searchP ctx6 combSolver c 5 b6 10)).1.map (·.2.1),
    (pview (searchP ctx6 combSolver c res b6 10)).1.map (·.2.1))

/-- **P1, least credit**: the reserve witnesses both candidates from credit 2; the slice leaves
both unresolved up to credit 10 and one at 11. -/
theorem p1_least :
    unresolvedAt 1 = ([true, true], [false, true]) ∧
    unresolvedAt 2 = ([true, true], [false, false]) ∧
    unresolvedAt 10 = ([true, true], [false, false]) ∧
    unresolvedAt 11 = ([false, true], [false, false]) := by
  decide +kernel

/-- The chain of three guards of P3 (K1.1): the slice needs credit 16 to witness its leaf, the
reserve 1. -/
theorem p1_chain3 :
    (pview (searchP natCtx combSolver 15 5 ResourceContracts.chain3 10)).1.map (·.2.1) = [true] ∧
    (pview (searchP natCtx combSolver 1 res ResourceContracts.chain3 10)).1.map (·.2.1) = [false] := by
  decide +kernel

/-! ## P2: the benchmarks of REPORT-C3b under the reserve

Each row beside its slice row in `Cleap.Tests.Prune` (`p_b2`, …). -/

theorem p2_b2 : pview (searchP natCtx combSolver 10 res b1 10) = ([], false, true, [], 2, 9, 2) := by
  decide +kernel

theorem p2_b3 : pview (searchP natCtx combSolver 40 res b3same 10) =
    ([(1, false, [0])], false, true, [], 2, 40, 2) := by
  decide +kernel

theorem p2_b4 : pview (searchP natCtx combSolver 10 res b4 10) = ([], false, true, [], 2, 5, 1) := by
  decide +kernel

theorem p2_b5 : pview (searchP natCtx combSolver 10 res b5 10) = ([], false, true, [], 3, 9, 2) := by
  decide +kernel

theorem p2_b6 : pview (searchP ctx6 combSolver 40 res b6 10) =
    ([(1, false, [0]), (1, false, [1])], false, true, [], 5, 40, 4) := by
  decide +kernel

theorem p2_b8 : pview (searchP ctx6 combSolver 40 res b8alt 10) =
    ([(0, false, [])], false, true, [], 2, 0, 0) := by
  decide +kernel

theorem p2_b9 : pview (searchP natCtx combSolver 40 res (.guard g1 (.atom twoX) (.hole xId)) 10) =
    ([(1, false, [1])], false, true, [], 2, 40, 2) := by
  decide +kernel

theorem p2_wide : pview (searchP ctx6 combSolver 40 res wide 30) = ([], false, true, [], 2, 10, 2) := by
  decide +kernel

theorem p2_b4rev : pview (searchP natCtx combSolver 40 res b4rev 10) =
    ([], false, true, [], 2, 10, 2) := by
  decide +kernel

/-! ## P2: where the reserve loses -/

/-- `wide` at credit 6: the slice refutes at the second guard; the reserve leaves that guard a
share of 1, nothing above the reserve, so the eight-way choice below is searched and its
leaves are unresolved. -/
theorem p2_wide6_slice : pview (searchP ctx6 combSolver 6 5 wide 30) =
    ([], false, true, [], 2, 6, 2) := by
  decide +kernel

theorem p2_wide6 : pview (searchP ctx6 combSolver 6 res wide 30) =
    ([(2, true, []), (2, true, []), (2, true, []), (2, true, []), (2, true, []), (2, true, []),
      (2, true, [])], true, false, [], 11, 6, 9) := by
  decide +kernel

/-- `b1` at credit 6: refuted at the guard under the slice, at the leaf under the reserve. -/
theorem p2_b1_6_slice : pview (searchP natCtx combSolver 6 5 b1 10) =
    ([], false, true, [], 2, 6, 2) := by
  decide +kernel

theorem p2_b1_6 : pview (searchP natCtx combSolver 6 res b1 10) =
    ([], false, true, [], 3, 6, 2) := by
  decide +kernel

end Cleap.Tests.ReservePolicy
