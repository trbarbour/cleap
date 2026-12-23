import Cleap.Std.ProdCore

/-!
# I4 of step P6: a module that imports the internal definitions only

doc/TASK-P6.md J8, I4. `Cleap.Std.ProdCore` is **documented as internal**: it holds the lift and
its typing table, and the owner's instances are built on it in `Cleap.Std.ProdInst`; clients
import the public `Cleap.Std.Prod`. The owner check is about derivations (a second `deriving
Lifted` for `Prod` is refused here too); it does not flag an import. This module pins what a
client that imports the internal module alone sees: the lift without its instances.
-/

namespace Cleap.Bridge.ProdCoreOnly

open KicsLean

/-- The lift is here. -/
example : Type := Prod.L N.L N.L

/--
error: failed to synthesize instance of type class
  Semantics (Prod.L N.L N.L) (Nat × Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
/-- Its runtime instances are not. -/
example : Simulates (Prod.L N.L N.L) (Nat × Nat) := inferInstance

end Cleap.Bridge.ProdCoreOnly
