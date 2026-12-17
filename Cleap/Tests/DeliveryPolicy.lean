import Cleap.Tests.ReservePolicy
import KicsLean.DeliveryPolicy

/-!
# Tests of delivery under fee policies and of the backward bound (step K2, part A3)

doc/TASK-K2.md H7, H8.

* **H7, no cap, no delivery.** Under `FeePolicy.whole` the chain of three guards of P3 leaves the
  leaf nothing, at credit 16 (where the slice delivers 1) and at credit 1000.
* **H8, the backward bound against `delivery_stage`.** `tb` posts `x = 0`, then makes two binary
  choices: three edges, `(1, 5), (2, 5), (2, 5)`, every child charged, target 1 (the test solver
  witnesses `x = 0` with fuel 1). Backwards the requirement is 39; forwards, with `A = 2` and three
  charges, `(1 + 3 · 5) · 2 ^ 3 = 128`. The least credit at which all four leaves are witnessed is
  39, so the backward bound is exact here; the first leaf (larger shares first) is witnessed from 36.
  On the chain of P3 (`A = 1`) both bounds are 16, the least credit.
-/

namespace Cleap.Tests.DeliveryPolicy

set_option synthInstance.maxSize 256

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.Prune
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.Constrained (xId)
open Cleap.Tests.ResourceContracts (chain3)

/-! ## H7 -/

theorem whole_starves :
    (pbfs natCtx combSolver FeePolicy.whole chain3 16 10).answers.map (·.2) = [0] ∧
    (pbfs natCtx combSolver FeePolicy.whole chain3 1000 10).answers.map (·.2) = [0] ∧
    (pbfs natCtx combSolver 5 chain3 16 10).answers.map (·.2) = [1] := by
  decide +kernel

/-! ## H8 -/

def c7 : ID := .prog [21]

/-- Paths `[20]` and `[21]` are branch sites; every other root is a number. -/
def ctx67 : TypingCtx := fun p => if p = [20] ∨ p = [21] then some .branch else some (.data .nat)

/-- `x = 0`, then two binary choices. -/
def tb : KicsLean.N.L := .guard g0 (.atom (eqC xId 0))
  (.choice c6 [0, 0] fun _ => .choice c7 [0, 0] fun _ => .hole xId)

theorem tb_bounds :
    reqBack [(1, 5), (2, 5), (2, 5)] 1 = 39 ∧ (1 + 3 * 5) * 2 ^ 3 = 128 ∧
    reqBack [(1, 5), (1, 5), (1, 5)] 1 = 16 ∧ (1 + 3 * 5) * 1 ^ 3 = 16 := by
  decide

/-- At credit 39 all four leaves are witnessed. -/
theorem tb_39 : pview (searchP ctx67 combSolver 39 5 tb 30) =
    ([(1, false, [0]), (1, false, [0]), (1, false, [0]), (1, false, [0])], false, true, [], 8, 39, 11) := by
  decide +kernel

/-- Whether every candidate of `tb` is witnessed, and whether one is. -/
def tbAt (c : Nat) : Bool × Bool :=
  ((searchP ctx67 combSolver c 5 tb 30).candidates.all (!·.label.isUnresolved),
    (searchP ctx67 combSolver c 5 tb 30).candidates.any (!·.label.isUnresolved))

/-- 39 is the least credit that witnesses all four; 36 the least that witnesses one. -/
theorem tb_least : tbAt 39 = (true, true) ∧ tbAt 36 = (false, true) ∧
    (List.range 39).all (fun c => !(tbAt c).1) = true ∧ (List.range 36).all (fun c => !(tbAt c).2) = true := by
  decide +kernel

/-! ## After Astra's review (W7, W8)

`tb`'s edges differ (`(1, 5)`, then two `(2, 5)`); the general comparison applies with `A = 2`,
`c = 5`. The halving policy keeps 5 of 10 and 0 of 1; the parity policy keeps 10 of 10 and 0 of
11. -/

theorem tb_le_forward : reqBack [(1, 5), (2, 5), (2, 5)] 1 ≤ (1 + 3 * 5) * 2 ^ 3 :=
  reqBack_le_forward_of_le (by decide) (by decide)

theorem keeps_rows :
    FeePolicy.half.keeps 10 = 5 ∧ FeePolicy.half.keeps 1 = 1 ∧ FeePolicy.half.keeps 0 = 0 ∧
    FeePolicy.parity.keeps 10 = 10 ∧ FeePolicy.parity.keeps 11 = 0 ∧
    FeePolicy.whole.keeps 10 = 0 ∧ (FeePolicy.slice 5).keeps 10 = 5 := by
  decide

end Cleap.Tests.DeliveryPolicy
