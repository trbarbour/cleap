import Cleap.Meta.Surface
import Cleap.Std.Peano
library_module generator
open Cleap.Std (N)

/-!
# Cleap.Std.Add: the addition the rules name (step E3.1)

doc/TASK-E3.md H5: a library function that a rule's statement names moves with its lift. The
pairing theory's recursion rules (`Cleap.Bridge.PairRecRules`) state facts about the lift of this
addition, and the generated pairings of recursive clients go through them; until step E3 it was
declared in the test module `Cleap.Tests.Constraints`, and it kept that name (H3),
`Cleap.Tests.Constraints.add`, until step E11.3 (doc/TASK-E11.md D5) moved it into the library's
namespace: `Cleap.Std.add`, with its lift `Cleap.Std.add.L` and every generated name under it. No alias
is left behind.
-/

namespace Cleap.Std

@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)

end Cleap.Std
