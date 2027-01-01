import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M206Every

/-!
# Cleap.Bridge.M206Confirm: `#m206_lazy`, `#logic_neg_confirm` with step M206's first check (a study)

doc/TASK-LEAN-AFTER-1570.md M206; doc/reports/REPORT-M206.md. Only the check differs from the command's. Step M206's other command, `#m206_mixed`, had the check that `#logic_neg_confirm` has since step M206A. **Private: no public command reads this module.**
-/

namespace Cleap.Bridge.M206Confirm

open Lean Meta Elab
open Cleap.Bridge.M159Confirm (Check runWith)
open Cleap.Bridge.GraphGen (atomically)

/-- `M206Every.confirmLazy` in place of `M206Lazy.confirmMixed`: every row is looked up in the list. -/
def lazyCheck : Check := M19Confirm.withReserve ``M206Every.confirmLazy ``M206Every.confirmLazyAny ``M206Every.confirm_of_lazy ``M206Every.confirmAny_of_lazy

def lazyCmd : Name := .mkSimple "#m206_lazy"

/-- `#m206_lazy ans [by w] as name`: `#logic_neg_confirm` with a check that reads only the rows that a line asks for, for all lines. -/
syntax (name := m206Lazy) "#m206_lazy " term:max (&" by " term:max)? " as " ident : command

@[command_elab m206Lazy]
def elabM206Lazy : Command.CommandElab := fun stx =>
  atomically (runWith lazyCmd lazyCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

end Cleap.Bridge.M206Confirm
