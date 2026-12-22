import Cleap.Meta.Connect
library_module generator

/-!
# Cleap.Std.Bool: the lift of Lean's `Bool` (step E3.1)

doc/TASK-E3.md H1; doc/DESIGN.md D42 ("`Bool` gets a canonical owner before its use widens"). The
generator lifts `=:=` and `&>` through `Bool.L`, so every client that writes a constraint needs
this lift, and the library must hold it. Until step E3 it was derived in the test module
`Cleap.Tests.Basic`, together with `List` and `Option`, which only examples use and which stay
there.
-/

deriving instance Lifted for Bool
