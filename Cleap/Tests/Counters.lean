import Cleap.Tests.ReservePolicy
import KicsLean.Counters

/-!
# Tests of the counters named apart, and the least credit of P1 (step K2, part A4)

doc/TASK-K2.md H9, H10, Y3.

* **H9, an attempt with no invocation.** `b1` at credit 0 under the slice: the guard `x = 0` is
  checked once with no fuel (one attempt, no fuel allocated), and the solver is never invoked.
  At credit 40, `b6` makes four attempts and four invocations.
* **H10, Y3, `p1_least` completed.** Under the slice, `b6` leaves both candidates unresolved at
  every credit up to 10, one at 11, and none from 12; so 12 is the least credit, and every credit
  below it is checked. Under the reserve both are witnessed from credit 2.
-/

namespace Cleap.Tests.Counters

set_option synthInstance.maxSize 256

open KicsLean
open Cleap.Tests.Branch
open Cleap.Tests.ExactStore (natCtx combSolver)
open Cleap.Tests.ReservePolicy (unresolvedAt)

/-! ## H9 -/

/-- One attempt, no fuel, no invocation. -/
theorem h9_attempt_without_invocation :
    (searchP natCtx combSolver 0 5 b1 10).attempts = 1 ∧
    (searchP natCtx combSolver 0 5 b1 10).fuelAllocated = 0 ∧
    invocations natCtx combSolver 5 b1 0 10 = 0 := by
  decide +kernel

/-- Four attempts, four invocations. -/
theorem h9_b6 :
    (searchP ctx6 combSolver 40 5 b6 10).attempts = 4 ∧
    invocations ctx6 combSolver 5 b6 40 10 = 4 := by
  decide +kernel

/-! ## H10, Y3 -/

/-- Under the slice no credit below 11 witnesses a `b6` candidate. -/
theorem p1_slice_below_11 :
    (List.range 11).all (fun c => (unresolvedAt c).1 == [true, true]) = true := by
  decide +kernel

/-- **Y3**: the least credit at which the slice witnesses both candidates is 12. -/
theorem p1_slice_least :
    unresolvedAt 11 = ([false, true], [false, false]) ∧
    unresolvedAt 12 = ([false, false], [false, false]) := by
  decide +kernel

/-- Under the reserve both candidates are witnessed at every credit from 2 to 12. -/
theorem p1_reserve_from_2 :
    ((List.range 11).map (· + 2)).all (fun c => (unresolvedAt c).2 == [false, false]) = true := by
  decide +kernel

end Cleap.Tests.Counters
