import Cleap
import Cleap.Std.Peano
import Audit.Types

/-!
# Cleap.Tests.E11PublicConst: no allowance left to hide a test constant (step E11.3, T4)

doc/TASK-E11.md D5, T4. A negative fixture (`Audit/Inventory.lean`, `fixtureModules`). Until step E11
the audit of public constants (`#audit_public_consts`, `Audit/Types.lean`) had a named allowance for the
lift of the library's addition under its test name, `Cleap.Tests.Constraints.add.L`. Step E11.3 moved the
addition to `Cleap.Std.add` and removed the allowance. This fixture declares a lifted addition at the
old name again and a function outside the test namespaces that calls it; treated as library
(`as library`), the module fails the audit, naming the old name: nothing is left to hide it. Kept out
of every production job.
-/

open Cleap.Std (N)

namespace Cleap.Tests.Constraints

/-- An addition at the name the allowance used to cover. -/
@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)

end Cleap.Tests.Constraints

namespace Cleap.E11PublicConst

/-- A function outside the test namespaces that calls it. -/
@[logic] def double (x : N) : N := Cleap.Tests.Constraints.add x x

end Cleap.E11PublicConst

/--
error: public constants: 144 generated statement(s) reach 6 constant(s) in a test namespace (A8 of doc/TASK-E10.md): [Cleap.Tests.Constraints.add.G,
 Cleap.Tests.Constraints.add.L,
 Cleap.Tests.Constraints.add.G._f,
 Cleap.Tests.Constraints.add.G.match_1,
 Cleap.Tests.Constraints.add.L._f,
 Cleap.Tests.Constraints.add.L.match_1]
  Cleap.E11PublicConst.double.L.aw: Cleap.Tests.Constraints.add.G (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.aw: Cleap.Tests.Constraints.add.L (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.aw: Cleap.Tests.Constraints.add.G._f (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.aw: Cleap.Tests.Constraints.add.G.match_1 (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.aw: Cleap.Tests.Constraints.add.L._f (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.aw: Cleap.Tests.Constraints.add.L.match_1 (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.good: Cleap.Tests.Constraints.add.G (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.good: Cleap.Tests.Constraints.add.L (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.good: Cleap.Tests.Constraints.add.G._f (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.good: Cleap.Tests.Constraints.add.G.match_1 (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.good: Cleap.Tests.Constraints.add.L._f (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.good: Cleap.Tests.Constraints.add.L.match_1 (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.keys: Cleap.Tests.Constraints.add.G (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.keys: Cleap.Tests.Constraints.add.L (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.keys: Cleap.Tests.Constraints.add.G._f (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.keys: Cleap.Tests.Constraints.add.G.match_1 (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.keys: Cleap.Tests.Constraints.add.L._f (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.keys: Cleap.Tests.Constraints.add.L.match_1 (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.legal: Cleap.Tests.Constraints.add.G (from Cleap.Tests.E11PublicConst)
  Cleap.E11PublicConst.double.L.legal: Cleap.Tests.Constraints.add.L (from Cleap.Tests.E11PublicConst)
-/
#guard_msgs in
#audit_public_consts as library Cleap.Tests.E11PublicConst
