import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M206Lazy

/-!
# Cleap.Bridge.M206Confirm: `#m206_lazy` and `#m206_mixed`, `#logic_neg_confirm` with step M206's checks (a study)

doc/TASK-LEAN-AFTER-1570.md M206; doc/reports/REPORT-M206.md. Only the check differs from the command's. **Private: no public command reads this module.**
-/

namespace Cleap.Bridge.M206Confirm

open Lean Meta Elab
open Cleap.Bridge.M159Confirm (Check runWith)
open Cleap.Bridge.GraphGen (atomically)

/-- The check of `f` and `g`. After a stop at the recursion depth the check before step M203A decides, where `M19Confirm.checked` lets it. -/
def with_ (f g ofF ofG : Name) : Check := fun r w => do
  match ← M19Confirm.computed f g ofF ofG r w with
  | .stopped limit e =>
    if limit == .depth then
      if maxRecDepth.get (← getOptions) < defaultMaxRecDepth then return ← M19Confirm.rowsChecked r w
      if ← M128Verdict.holds (← mkEq (mkApp (mkConst ``M203Fast.longSum) w) (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true)) then return ← M19Confirm.rowsChecked r w
    return .stopped limit e
  | v => return v

/-- `M206Lazy.confirmLazy` in place of `M203Fast.confirmFast`: every row is looked up in the list. -/
def lazyCheck : Check := with_ ``M206Lazy.confirmLazy ``M206Lazy.confirmLazyAny ``M206Lazy.confirm_of_lazy ``M206Lazy.confirmAny_of_lazy
/-- `M206Lazy.confirmMixed`: the first 16 lines so, and the rest with step M203's trees. -/
def mixedCheck : Check := with_ ``M206Lazy.confirmMixed ``M206Lazy.confirmMixedAny ``M206Lazy.confirm_of_mixed ``M206Lazy.confirmAny_of_mixed

def lazyCmd : Name := .mkSimple "#m206_lazy"

/-- `#m206_lazy ans [by w] as name`: `#logic_neg_confirm` with a check that reads only the rows that a line asks for. -/
syntax (name := m206Lazy) "#m206_lazy " term:max (&" by " term:max)? " as " ident : command

@[command_elab m206Lazy]
def elabM206Lazy : Command.CommandElab := fun stx =>
  atomically (runWith lazyCmd lazyCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

def mixedCmd : Name := .mkSimple "#m206_mixed"

/-- `#m206_mixed ans [by w] as name`: `#logic_neg_confirm` with a check that reads only the rows that a line asks for, up to line 16. -/
syntax (name := m206Mixed) "#m206_mixed " term:max (&" by " term:max)? " as " ident : command

@[command_elab m206Mixed]
def elabM206Mixed : Command.CommandElab := fun stx =>
  atomically (runWith mixedCmd mixedCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

end Cleap.Bridge.M206Confirm
