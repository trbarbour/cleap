import Cleap.Bridge.M19Confirm

/-!
# Cleap.Bridge.M128Typed: the kernel's reason for a failed check, kept (step M128, an experiment)

doc/TASK-LEAN-AFTER-1017.md M128; doc/reports/REPORT-M128.md. No command uses this. The kernel says by a constructor of `Kernel.Exception` why it doesn't add a declaration. `Lean.addDecl` turns every one of them but `interrupted` into the text of an ordinary error.
So `#logic_neg_confirm`, which catches that error, can't tell a check that ran out of depth from evidence that is wrong.

`checked` asks the kernel once, as `M19Confirm.checked` does, and keeps the constructor. Each failure also has the exception that `addDecl` throws for it. `outcome` then reads a reason only after a rejection, and a reader that stops doesn't replace the verdict.
-/

open Lean Meta Elab
open Cleap.Bridge.M19Confirm (Asked readRefusal)

namespace Cleap.Bridge.M128Typed

/-- A limit of the kernel. -/
inductive Limit where | depth | heartbeats | memory
  deriving BEq, Repr

/-- What the kernel said of a theorem. `asThrown` is the exception that `addDecl` throws in its place. -/
inductive Verdict where
  /-- It is added. The expression is its name. -/
  | accepted (proof : Expr)
  /-- The proof has another type than the statement. For a proof by `rfl` of `f x = true`: `f x` isn't `true`. -/
  | rejected (asThrown : Exception)
  /-- The check wasn't finished. This says nothing about the proof. -/
  | stopped (limit : Limit) (asThrown : Exception)

/-- What `throwKernelException` makes of `e`. -/
def thrown (e : Kernel.Exception) : CoreM Exception :=
  tryCatchRuntimeEx (do throwKernelException e) pure

/-- **The kernel's verdict, by its constructor.** An interruption is thrown on. Any other failure isn't one that this adapter knows, and is thrown as `addDecl` does. -/
def Verdict.failed (e : Kernel.Exception) : CoreM Verdict := do
  match e with
  | .declTypeMismatch .. => return .rejected (← thrown e)
  | .deepRecursion => return .stopped .depth (← thrown e)
  | .deterministicTimeout => return .stopped .heartbeats (← thrown e)
  | .excessiveMemory => return .stopped .memory (← thrown e)
  | _ => throwKernelException e

/-- **`mkAuxLemma [] type proof`, with the kernel's answer kept.** One check, under the limits of the options, as `addDecl` has them. A theorem of the same type that is there already is used again, as `mkAuxLemma` does. After a failure the environment is the old one: no axiom is
left in place of the theorem. -/
def auxLemma (type proof : Expr) : MetaM Verdict := do
  let env ← getEnv
  let key := { type, isPrivate := !env.isExporting, defeq := false }
  if let some (name, []) := (auxLemmasExt.getState env).lemmas.find? key then return .accepted (mkConst name)
  let name ← mkAuxDeclName (kind := `_proof)
  let decl : Declaration := .thmDecl { name, levelParams := [], type, value := proof }
  let opts ← getOptions
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .ok env =>
    setEnv (auxLemmasExt.modifyState env fun s => ⟨s.lemmas.insert key (name, [])⟩)
    return .accepted (mkConst name)
  | .error e => Verdict.failed e

/-- `M19Confirm.checked`, with the kernel's answer kept. -/
def checked (r : Asked) (w : Expr) : MetaM Verdict := do
  auxLemma (← mkEq (← r.at_ ``M19Cert.confirm ``M19Cert.confirmAny w) (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true))

/-- What is said of evidence. -/
inductive Outcome where
  | accepted (proof : Expr)
  /-- The kernel rejected it, and this is the reason that reduction in `Meta` gives. The reason itself isn't proved. -/
  | refused (why : M19Cert.Refusal) (asThrown : Exception)
  /-- The kernel rejected it, and no reason was read. `reader?` is what stopped the reading, if something did. -/
  | unexplained (reader? : Option Exception) (asThrown : Exception)
  /-- The kernel stopped. This says nothing about the evidence, and no reason is looked for. -/
  | stopped (limit : Limit) (asThrown : Exception)

/-- **The verdict first, then the reason.** -/
def outcome (r : Asked) (w : Expr) : MetaM Outcome := do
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

def Limit.text : Limit → String
  | .depth => "the recursion depth limit" | .heartbeats => "the heartbeat limit" | .memory => "the memory limit"

def Outcome.text : Outcome → MessageData
  | .accepted _ => "accepted"
  | .refused why _ => m!"rejected: {why.text}"
  | .unexplained none _ => "rejected, and no reason is read"
  | .unexplained (some x) _ => m!"rejected, and the reading of a reason stopped: {x.toMessageData}"
  | .stopped l _ => m!"undecided: the check stopped at {l.text}"

end Cleap.Bridge.M128Typed
