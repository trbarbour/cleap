import Cleap
import Cleap.Std.Peano
import Audit.Types

/-!
# Cleap.Tests.E10PublicConst: a generated statement that reaches a test constant (step E10.5, T6)

doc/TASK-E10.md A8, T6. A negative fixture (`Audit/Inventory.lean`, `fixtureModules`): a lifted
function `Cleap.E10PublicConst.useHelper`, outside any test namespace, calls
`Cleap.Tests.E10PublicConst.helper`, which is in one, so the statements generated for `useHelper`
mention `helper`'s lift. Treated as library (`as library`), the module fails the audit of public
constants, which names the constants. Kept out of every production job.
-/

open Cleap.Std (N)

namespace Cleap.Tests.E10PublicConst

/-- A test's function. -/
@[logic] def helper : N → N
  | x => N.succ x

end Cleap.Tests.E10PublicConst

namespace Cleap.E10PublicConst

/-- A function outside the test namespace that calls it. -/
@[logic] def useHelper (x : N) : N := Cleap.Tests.E10PublicConst.helper x

end Cleap.E10PublicConst

/--
error: public constants: 12 generated statement(s) reach 1 constant(s) in a test namespace (A8 of doc/TASK-E10.md): [Cleap.Tests.E10PublicConst.helper.L]
  Cleap.E10PublicConst.useHelper.L.aw: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.E10PublicConst.useHelper.L.good: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.E10PublicConst.useHelper.L.keys: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.E10PublicConst.useHelper.L.legal: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.E10PublicConst.useHelper.L.mono: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.E10PublicConst.useHelper.L.typed: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.Tests.E10PublicConst.helper.L.aw: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.Tests.E10PublicConst.helper.L.good: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.Tests.E10PublicConst.helper.L.keys: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.Tests.E10PublicConst.helper.L.legal: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.Tests.E10PublicConst.helper.L.mono: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
  Cleap.Tests.E10PublicConst.helper.L.typed: Cleap.Tests.E10PublicConst.helper.L (from Cleap.Tests.E10PublicConst)
-/
#guard_msgs in
#audit_public_consts as library Cleap.Tests.E10PublicConst
