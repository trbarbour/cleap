import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.NamesDefs: logic definitions used across a module boundary (TASK-3y Y3)
-/

namespace Cleap.Tests.Names

open Cleap.Tests

namespace Lib
@[logic] def coin : N := .zero <|> .succ .zero
@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)
end Lib

end Cleap.Tests.Names
