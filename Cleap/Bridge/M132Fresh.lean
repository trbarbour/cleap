import Lean

/-!
# Cleap.Bridge.M132Fresh: one kernel check with a count of its own (step M132, an experiment)

doc/TASK-LEAN-AFTER-1017.md M132; doc/reports/REPORT-M132.md. `#logic_neg_find` uses `checkAnew` (step LU4). The kernel counts heartbeats for each thread and goes on counting from check to check (step M116). So a check here has a thread of its own. This module needs only Lean, so that `scripts/m132` can also run it as machine code.
-/

open Lean

namespace Cleap.Bridge.M132Fresh

/-- The kernel's check as an action. A function of its own, never inlined: the check is pure, and the compiler otherwise runs it where the action is made, on the caller's thread and count. -/
@[noinline] def checkHere (env : Environment) (beats depth : USize) (decl : Declaration) (token? : Option IO.CancelToken) : BaseIO (Except Kernel.Exception Environment) :=
  return env.addDeclCore beats depth decl token?

/-- **`decl` checked on a new thread, and the environment with it.** The caller's environment isn't changed. -/
def checkAnew (env : Environment) (beats depth : USize) (decl : Declaration) (token? : Option IO.CancelToken) : BaseIO (Except Kernel.Exception Environment) := do
  IO.wait (← BaseIO.asTask (checkHere env beats depth decl token?) (prio := .dedicated))

end Cleap.Bridge.M132Fresh
