import Cleap.Bridge.M19Confirm

/-!
# Cleap.Bridge.M128Typed: the kernel's reason for a failed check, kept (step M128, an experiment)

doc/TASK-LEAN-AFTER-1017.md M128; doc/reports/REPORT-M128.md. No command uses `outcome`. The kernel says by a constructor of `Kernel.Exception` why it doesn't add a declaration. `Lean.addDecl` turns every one of them but `interrupted` into the text of an ordinary error.
So `#logic_neg_confirm`, which caught that error until step M128A, couldn't tell a check that ran out of depth from evidence that is wrong.

`M19Confirm.checked` asks the kernel once and keeps the constructor. Both the types and the check began here and are in `M128Verdict` since the command uses them (step M128A). `byLean` is the old route, for comparison. Each failure also has the exception that `addDecl` throws for it. `outcome` then reads a reason only after a rejection, and a reader that stops doesn't replace the verdict.
-/

open Lean Meta Elab
open Cleap.Bridge.M19Confirm (Asked readRefusal checked)
open Cleap.Bridge.M128Verdict (Limit)

namespace Cleap.Bridge.M128Typed

/--
**One check with the whole heartbeat limit.** The kernel counts its heartbeats for each thread, not for each declaration, and `addDeclCore` doesn't start the count again. A second check on the same thread would have only what the first left, and after a stop nothing. Lean starts the count
at 0 when a task begins, so the check is a task. `Lean.addDecl` gets the same without saying so for a single theorem, from the promises of `addConstAsync`.
-/
def checkFresh (env : Environment) (beats depth : USize) (decl : Declaration) (cancelTk? : Option IO.CancelToken) : Except Kernel.Exception Environment :=
  (Task.spawn fun _ => env.addDeclCore beats depth decl cancelTk?).get

/-- The route of the command until step M128A: Lean's `mkAuxLemma`, which turns the kernel's answer into an error's text. The statement is the one that the command asked the kernel until step M166A. -/
def byLean (r : Asked) (w : Expr) : MetaM Expr := do
  return mkConst (← mkAuxLemma [] (← mkEq (← r.at_ ``M19Cert.confirm ``M19Cert.confirmAny w) (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true)))

/-- What is said of evidence. -/
inductive Outcome (ε : Type) where
  | accepted (proof : Expr)
  /-- The kernel rejected it, and this is the reason that reduction in `Meta` gives. The reason itself isn't proved. -/
  | refused (why : M19Cert.Refusal) (asThrown : ε)
  /-- The kernel rejected it, and no reason was read. `reader?` is what stopped the reading, if something did. -/
  | unexplained (reader? : Option ε) (asThrown : ε)
  /-- The kernel stopped. This says nothing about the evidence, and no reason is looked for. -/
  | stopped (limit : Limit) (asThrown : ε)

/-- **The verdict first, then the reason.** -/
def outcome (r : Asked) (w : Expr) : MetaM (Outcome Exception) := do
  match ← checked r w with
  | .accepted p => return .accepted p
  | .stopped l e => return .stopped l e
  | .rejected e =>
    let read : MetaM (Except Exception (Option M19Cert.Refusal)) :=
      tryCatchRuntimeEx (.ok <$> do readRefusal (← r.at_ ``M19Cert.refusal? ``M19Cert.refusalAny? w)) fun x => return .error x
    match ← read with
    | .ok (some why) => return .refused why e
    | .ok none => return .unexplained none e
    | .error x => return .unexplained (some x) e

def Outcome.text : Outcome Exception → MessageData
  | .accepted _ => "accepted"
  | .refused why _ => m!"rejected: {why.text}"
  | .unexplained none _ => "rejected, and no reason is read"
  | .unexplained (some x) _ => m!"rejected, and the reading of a reason stopped: {x.toMessageData}"
  | .stopped l _ => m!"undecided: the check stopped at {l.text}"

end Cleap.Bridge.M128Typed
