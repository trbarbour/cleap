import Cleap.Tests.Constraints
import Cleap.Tests.Shapes
open Cleap.Std (N)

/-!
# Cleap.Tests.Evidence: generated refinement evidence (TASK-3i I3, J2, J7)

The generator proves every generated function in scope monotone (`Cleap.Meta.Evidence`), and a
query gets a `Refining` bundle, so the verified multi-round search `Refining.search` accepts it.

* V1: single-unit group (`add`), the milestone query `q` and its bundle `q.R`;
  `Refining.search` on `q.R` is exhaustive with answers `0, 1, 2`, by `decide +kernel`.
* V2: a group with an auxiliary unit (`half`, flattened) and a mutual group across result
  types (`isEven`/`isOdd`, `N → Bool`).
* V3: out of scope, silently without evidence: an unconnected type (`mixed` over `T`).
* V4: no evidence, no bundle: a query at an unconnected type has no `R`, so `Refining.search`
  can't be applied to it (H4).
-/

namespace Cleap.Tests.Evidence

open Cleap.Tests Cleap.Tests.Constraints Cleap.Tests.Shapes

/-! ## V1 -/

/-- info: Cleap.Tests.Constraints.add.L is monotone: Cleap.Tests.Constraints.add.L.mono -/
#guard_msgs in #logic_evidence Cleap.Tests.Constraints.add.L

/-- info: Cleap.Tests.Constraints.q.L is monotone: Cleap.Tests.Constraints.q.L.mono -/
#guard_msgs in #logic_evidence q.L

/-- The statement the generator proves for `add`: monotone in fuel and both arguments. -/
example {n n' : Nat} (hn : n ≤ n') {x x' y y' : N.L} (hx : KicsLean.ApproxOrder.le x x')
    (hy : KicsLean.ApproxOrder.le y y') :
    KicsLean.ApproxOrder.le (Constraints.add.L n x y) (Constraints.add.L n' x' y') :=
  Constraints.add.L.mono n n' hn x x' hx y y' hy

/-- The bundle: run is `q.L`, the refinement the generated theorem. -/
example : KicsLean.Refining N.L := q.R
example : q.R.run = q.L := rfl

/-- The real multi-round search, by the kernel: exhaustive, answers `0, 1, 2`. -/
theorem q_search :
    (q.R.search 8).flags.exhaustive = true ∧ values ⟨(q.R.search 8).answers, (q.R.search 8).flags, 0⟩ =
      [some (n 0), some (n 1), some (n 2)] := by
  decide +kernel

/-! ## V2 -/

/-- info: Cleap.Tests.Shapes.half.L is monotone: Cleap.Tests.Shapes.half.L.mono -/
#guard_msgs in #logic_evidence half.L

/-- info: Cleap.Tests.Shapes.half.A1.L is monotone: Cleap.Tests.Shapes.half.A1.L.mono -/
#guard_msgs in #logic_evidence half.A1.L

mutual
  @[logic] def isEven : N → Bool
    | .zero => true
    | .succ m => isOdd m
  @[logic] def isOdd : N → Bool
    | .zero => false
    | .succ m => isEven m
end

/-- info: Cleap.Tests.Evidence.isEven.L is monotone: Cleap.Tests.Evidence.isEven.L.mono -/
#guard_msgs in #logic_evidence isEven.L

/-- info: Cleap.Tests.Evidence.isOdd.L is monotone: Cleap.Tests.Evidence.isOdd.L.mono -/
#guard_msgs in #logic_evidence isOdd.L

/-! ## V3 -/

/-- info: Cleap.Tests.Shapes.mixed.L has no evidence: type `Cleap.Tests.Shapes.T.L` is not connected to the runtime -/
#guard_msgs in #logic_evidence mixed.L

/-! ## V4 -/

instance : Nonempty T := ⟨.leaf⟩

@[logic] def someT : T := free

/-- error: Unknown identifier `someT.R` -/
#guard_msgs in #check someT.R

end Cleap.Tests.Evidence
