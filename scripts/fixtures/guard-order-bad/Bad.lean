-- Fixture for scripts/check-guard-order.sh (CG1): the shape of PR 273's panic.
import Lean
open Lean Meta
def isPairNatBad (ty : Expr) : MetaM Bool := do
  return ty.isAppOfArity ``Prod 2 && (← whnf ty.appFn!.appArg!).isConstOf ``Nat
