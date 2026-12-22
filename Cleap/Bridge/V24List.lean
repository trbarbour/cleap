import Cleap.Std.Bool

/-!
# Cleap.Bridge.V24List: the lift of Lean's `List` (step V24.3)

doc/TASK-V24.md S6. The class of `List.filter` is stated on this lift, so the procedure that decides on a
unit of the class imports it. It was derived in the test module `Cleap.Tests.Basic`, which now imports it
from here. The library has no use for it yet: when source programs may recur over lists, its owner is to be
a library module, as `Cleap.Std.Bool` is for `Bool`.
-/

deriving instance Lifted for List
