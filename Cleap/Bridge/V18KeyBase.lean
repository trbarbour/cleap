import Cleap.Tests.Basic

/-!
# Cleap.Bridge.V18KeyBase: a lifted recursion whose record the lifter keys (step V18, T4)

`keyed` is lifted here, so the lifter writes one record key under `keyed.G` (step V18.3).
`Cleap.Bridge.V18KeyForge` writes a second key under the same declaration; `V18Tests` imports both.
-/

namespace Cleap.Bridge.V18KeyBase

open Cleap.Tests (N)

/-- A recursion with a choice at each step. -/
@[logic] def keyed : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (keyed x y) <|> N.zero

end Cleap.Bridge.V18KeyBase
