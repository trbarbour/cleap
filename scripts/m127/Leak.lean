import Cleap.Bridge.M127Boundary

/-! A command gives a part of its work a token of its own and lets the interruption out. The command's own token isn't set, so Lean goes on. -/
open Lean Elab Command

/-- Adds `n`, and is then interrupted by its own token. -/
def part (n : Name) : CommandElabM Unit := Cleap.Meta.Atomic.atomically do
  liftCoreM (addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit 3, hints := .abbrev, safety := .safe }))
  let t ← IO.CancelToken.new
  t.set
  withReader ({ · with cancelTk? := some t }) (liftCoreM Core.checkInterrupted)

elab "#leak" : command => part `left
elab "#leak_isolated" : command => Cleap.Bridge.M127Boundary.isolated (part `left_isolated)

theorem before : True := trivial
#leak
#leak_isolated
theorem after : True := trivial
