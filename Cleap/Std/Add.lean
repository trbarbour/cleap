import Cleap.Std.Peano
open Cleap.Std (N)

/-!
# Cleap.Std.Add: the addition the rules name (step E3.1)

doc/TASK-E3.md H5: a library function that a rule's statement names moves with its lift. The
pairing theory's recursion rules (`Cleap.Bridge.PairRecRules`) state facts about the lift of this
addition, and the generated pairings of recursive clients go through them; until step E3 it was
declared in the test module `Cleap.Tests.Constraints`. It keeps its name (H3):
`Cleap.Tests.Constraints.add`.
-/

namespace Cleap.Tests.Constraints

open Cleap.Tests

@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)

end Cleap.Tests.Constraints
