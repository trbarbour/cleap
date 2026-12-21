import Cleap.Meta.PairGen

/-!
# Cleap.Bridge.E12NoProvBase: a recursion whose derived lemma has no provider (step E12.1, T1b)

doc/TASK-E12.md F1. Until step E13 the T1b diamond used the library's addition; step E13.1 gave
`Cleap.Std.add.toRef_rec` one provider (`Cleap.Bridge.AddRefRec`), so the diamond with no common
provider uses this test recursion, `thr` (the same shape as the addition), whose reference form
`thr.toRef_rec` no module provides.
-/

open Cleap.Std (N)

namespace Cleap.Bridge.E12NoProvBase

/-- Addition again, under a test name. -/
@[logic] def thr : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (thr x y)

end Cleap.Bridge.E12NoProvBase
