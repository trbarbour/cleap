import Cleap.Bridge.M132Fresh

/-!
# Cleap.Bridge.M128Verdict: one kernel check of a theorem, with the kernel's own answer (steps M128, M128A)

doc/reports/REPORT-M128.md. The kernel says by a constructor of `Kernel.Exception` why it doesn't add a declaration. `Lean.addDecl` turns every one of them but `interrupted` into the text of an ordinary error, and then a check that ran out of depth looks like a proof that is wrong.
`auxLemma` is Lean's `mkAuxLemma` for a theorem without universes, and keeps the constructor. `#logic_neg_confirm` uses it since step M128A.
-/

open Lean Meta

namespace Cleap.Bridge.M128Verdict

/-- A limit of the kernel. -/
inductive Limit where | depth | heartbeats | memory
  deriving BEq, Repr

/-- What the kernel said of a theorem. `asThrown` is the exception that `addDecl` throws in its place.

`ε` is `Exception`. As a parameter it keeps the theorems that Lean makes for a type, such as `stopped.injEq`, free of the axiom of choice, which `Exception` needs. -/
inductive Verdict (ε : Type) where
  /-- It is added. The expression is its name. -/
  | accepted (proof : Expr)
  /-- The proof has another type than the statement. For a proof by `rfl` of `f x = true`: `f x` isn't `true`. -/
  | rejected (asThrown : ε)
  /-- The check wasn't finished. This says nothing about the proof. -/
  | stopped (limit : Limit) (asThrown : ε)

/-- What `throwKernelException` makes of `e`. -/
def thrown (e : Kernel.Exception) : CoreM Exception :=
  tryCatchRuntimeEx (do throwKernelException e) pure

/-- **The kernel's verdict, by its constructor.** An interruption is thrown on. Any other failure isn't one that this adapter knows, and is thrown as `addDecl` does. -/
def Verdict.failed (e : Kernel.Exception) : CoreM (Verdict Exception) := do
  match e with
  | .declTypeMismatch .. => return .rejected (← thrown e)
  | .deepRecursion => return .stopped .depth (← thrown e)
  | .deterministicTimeout => return .stopped .heartbeats (← thrown e)
  | .excessiveMemory => return .stopped .memory (← thrown e)
  | _ => throwKernelException e

/--
**Starts the heartbeat count of this thread at 0.** The kernel compares its limit with the count of the thread, and a check doesn't start that again, so a second check would have only what the first left. Lean does it when a task begins, also one that runs at once on the same thread. `Lean.addDecl`
gets it in this way for a theorem, without saying so (REPORT-M128). `M132Fresh.checkAnew` gives the check a thread of its own instead. That shares the terms between two threads, and reading the reason of a long derivation then took 3 to 8% longer.
-/
@[noinline] def countAnew : BaseIO Unit := do
  let p ← IO.Promise.new (α := Unit)
  let t := p.result?.map (sync := true) fun _ => ()
  p.resolve ()
  IO.wait t

/-- **`mkAuxLemma [] type proof`, with the kernel's answer kept.** One check, under the limits of the options, as `addDecl` has them, with the whole heartbeat limit (`countAnew`). A theorem of the same type that is there already is used again, as `mkAuxLemma` does. After a failure the environment is the old one: no axiom is
left in place of the theorem. -/
def auxLemma (type proof : Expr) : MetaM (Verdict Exception) := do
  let env ← getEnv
  let key := { type, isPrivate := !env.isExporting, defeq := false }
  if let some (name, []) := (auxLemmasExt.getState env).lemmas.find? key then return .accepted (mkConst name)
  let name ← mkAuxDeclName (kind := `_proof)
  let decl : Declaration := .thmDecl { name, levelParams := [], type, value := proof }
  let opts ← getOptions
  countAnew
  match ← M132Fresh.checkHere (← getEnv) (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .ok env =>
    setEnv (auxLemmasExt.modifyState env fun s => ⟨s.lemmas.insert key (name, [])⟩)
    return .accepted (mkConst name)
  | .error e => Verdict.failed e

/-- **Whether the kernel accepts `proof` as a proof of `type`**, under the limits of the options, with the whole heartbeat limit. Nothing is added. `false` says that the proof is wrong or that the check stopped.

A wrong `rfl` shows as another type of the whole proof, or, inside an application, as an argument that doesn't fit. Any other failure is thrown as `addDecl` does. -/
def holds (type proof : Expr) : MetaM Bool := do
  let decl : Declaration := .thmDecl { name := `Cleap.Bridge.M128Verdict.held, levelParams := [], type, value := proof }
  let opts ← getOptions
  countAnew
  match ← M132Fresh.checkHere (← getEnv) (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .ok _ => return true
  | .error (.appTypeMismatch ..) => return false
  | .error e =>
    discard <| Verdict.failed e
    return false

def Limit.text : Limit → String
  | .depth => "the recursion depth limit" | .heartbeats => "the heartbeat limit" | .memory => "the memory limit"

end Cleap.Bridge.M128Verdict
