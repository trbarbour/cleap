import Cleap.Bridge.M127Boundary

/-! The token of the command itself is set, as by an editor, after a definition was added. Nothing after `#stop` may run. -/
open Lean Elab Command

elab "#stop" : command => Cleap.Meta.Atomic.atomically do
  liftCoreM (addDecl (.defnDecl { name := `left, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit 3, hints := .abbrev, safety := .safe }))
  let some t := (← read).cancelTk? | throwError "no token"
  t.set
  liftCoreM Core.checkInterrupted

theorem before : True := trivial
#stop
theorem after : True := trivial
