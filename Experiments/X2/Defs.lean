import Experiments.Meta.Testing

/-!
# X2, first module: logic definitions that `Experiments.X2.Names` uses across an import
-/

namespace X2

inductive N where
  | zero
  | succ (n : N)
  deriving Inhabited

namespace Lib

@[logic] def coin : N := .zero <|> .succ .zero

@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)

end Lib

end X2
