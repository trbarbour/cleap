import Lean
import Cleap.Category
library_module generator

/-!
# Cleap.Meta.Atomic: a failed generator leaves nothing (step E8.2)

doc/TASK-E8.md H1–H3. A generator that emits several declarations, and registers them in environment
extensions, either commits all of it or none. Lean 4.25 makes "none" harder than it looks: on a kernel
error, `Lean.addDecl` adds the rejected declaration's name **as an axiom** before it rethrows, for
error recovery (step E7, F2). A metaprogram that catches the error and carries on keeps that axiom,
and the command returns normally. So no generator rolls back by hand; every rollback goes through
this module, and only this module calls `setEnv` (checked by `scripts/test-checks.sh`).

* **`atomically x`** (H1, H2): the shared wrapper of a generator's entry point. It runs `x` with
  asynchronous elaboration off, so a kernel error is raised inside `x` and not after the command. On
  an exception, or when `x` logged a new error without raising one, the environment is restored to
  what it was before `x`: every declaration, every recovery axiom, and the state of every environment
  extension (registrations, claim slots, origin records, audit records), all of which live in the
  `Environment` value. An exception is rethrown and says why; errors `x` logged stay and say why.
* **`attempt label x`** (H3): one unit of work that may fail alone (a proof that may fail, one claim
  of `#logic_derive_claims`). Like `atomically`, but a failure is a value: the environment and the
  messages are restored and the reason returned, and the caller records it and carries on.
* **`dryRun x`**: runs `x` and restores the environment and the messages whatever happens (a check
  that emits nothing, a validation before emission).
* **`restoringEnv x`**: runs `x` and restores the environment whatever happens, keeping the messages
  (temporary declarations such as the stubs of `Cleap.Meta.withStubs`).

The `Environment` value is the whole state that a rollback must restore: Lean keeps the constants and
every environment extension's state in it. The command state's name generator and macro scopes are
not restored (they only grow, so a later fresh name can't clash), nor its info trees (editor data).

## Failure injection (tests T1, T2 of doc/TASK-E8.md)

Two options inject a kernel error, by adding a theorem of `False` proved by `True.intro`, which the
kernel rejects (and which Lean then adds as a recovery axiom):

* `cleap.test.injectFailure`: in `atomically`, after `x` succeeded: after the generator's last
  declaration and registration, so every one of them must be rolled back, as must the recovery axiom.
  Only the outermost `atomically` injects: it clears the option for `x`.
* `cleap.test.injectFailureAt = "n"`: in `attempt n`, after `x` succeeded.

* `cleap.test.injectAt = "p"` (step E9, doc/TASK-E9.md W2): at the generator's checkpoint `p`
  (`checkpoint p`), the first time the generator reaches it. The emitters call `checkpoint "decl"`
  after each declaration they add and record, and `checkpoint "bundle"` after each bundle they add and
  record, so `"decl"` injects after the **first** declaration and `"bundle"` after the first bundle
  (a bundle writes the proof record, `generatedProofExt`, that a plain definition doesn't). The
  injection is an exception inside the generator's own work, so the enclosing `atomically` rolls it
  back like any other failure.
* `cleap.test.dropRecord = "n"` (step E9, T1): an emitter that consults `recordable n` skips recording
  the declaration `n`, which is still added: a generator with one emitted declaration left
  unrecorded, for the registration check to find (`Cleap.Meta.PairTarget.addGenTheorem` consults it).
* `cleap.test.eraseOrigins` (step P20, R3; not an injection): the lifter records no origin of a binder
  (`Cleap.Meta.binderOriginExt`), which must change nothing but what a reason shows.

Off by default. They may be declared and read in library modules; they are set only in fixture
modules, and in this module, which clears `injectFailure` for the inner work (W5 of doc/TASK-E9.md,
checked as text by `scripts/test-checks.sh` §10: a guard against accident, no proof about clients).
-/

open Lean Elab Command

namespace Cleap.Meta.Atomic

register_option cleap.test.injectFailure : Bool := {
  defValue := false
  descr := "test only (doc/TASK-E8.md T1): the outermost generator wrapper injects a kernel error after the generator's own work, which must then be rolled back"
}

register_option cleap.test.injectFailureAt : String := {
  defValue := ""
  descr := "test only (doc/TASK-E8.md T2): `Cleap.Meta.Atomic.attempt n` with this `n` injects a kernel error after its unit's own work"
}

register_option cleap.test.injectAt : String := {
  defValue := ""
  descr := "test only (doc/TASK-E9.md W2): a generator's checkpoint with this name (\"decl\": after the first declaration; \"bundle\": after the first bundle) injects a kernel error"
}

register_option cleap.test.dropRecord : String := {
  defValue := ""
  descr := "test only (doc/TASK-E9.md T1): an emitter that consults `Cleap.Meta.Atomic.recordable` adds the declaration with this name and does not record it"
}

register_option cleap.test.eraseOrigins : Bool := {
  defValue := false
  descr := "test only (doc/TASK-P20.md R3): the lifter records no origin of a binder, which must change nothing but what a reason shows"
}

/-- The text an injected failure's message starts with. -/
def injectedMarker : String := "cleap.test: injected kernel failure"

/-- The name of the theorem an injection tries to add (rejected by the kernel, then added by Lean as
a recovery axiom, then rolled back). -/
def injectedName : Name := `Cleap.Meta.Atomic.injected

/-- What a rollback restores: the environment (constants and extension states) and the messages. -/
structure Saved where
  env : Environment
  messages : MessageLog

/-- A monad whose environment and messages can be saved and restored, and whose options can be
changed for a computation. -/
class MonadAtomic (m : Type → Type) where
  save : m Saved
  /-- Restores the environment; the messages too when `messages` is set. -/
  restore (s : Saved) (messages : Bool) : m Unit
  withOpts {α : Type} : (Options → Options) → m α → m α
  /-- Runs a `CoreM` computation (the injected failure). -/
  core {α : Type} : CoreM α → m α

instance : MonadAtomic CommandElabM where
  save := return { env := ← getEnv, messages := (← get).messages }
  restore s msgs := do
    setEnv s.env
    if msgs then modify fun st => { st with messages := s.messages }
  withOpts f x := withScope (fun sc => { sc with opts := f sc.opts }) x
  core x := liftCoreM x

instance : MonadAtomic CoreM where
  save := return { env := ← getEnv, messages := (← getThe Core.State).messages }
  restore s msgs := do
    setEnv s.env
    if msgs then modify fun st => { st with messages := s.messages }
  withOpts f x := withOptions f x
  core x := x

/-- The errors in `now` that `before` did not have (messages are only appended within a command). -/
def newErrors (before now : MessageLog) : List Message :=
  (now.toList.drop before.toList.length).filter (·.severity == .error)

/-- The number of errors among a log's messages. -/
def errorCount (log : MessageLog) : Nat :=
  (log.toList.filter (·.severity == .error)).length

/-- The options a wrapped computation runs with: asynchronous elaboration off (a kernel error is
raised where it happens), and no command-level injection (only the outermost wrapper injects). -/
def innerOpts (o : Options) : Options :=
  cleap.test.injectFailure.set (Elab.async.set o false) false

/-- **The injected failure**: a theorem the kernel rejects. Lean adds its name as a recovery axiom,
then the error is raised, marked. -/
def injectKernelError : CoreM Unit := do
  try
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl { name := injectedName, levelParams := [], type := mkConst ``False,
                          value := mkConst ``True.intro })
  catch e =>
    throwError m!"{injectedMarker}: {e.toMessageData}"
  throwError m!"{injectedMarker}: internal error, the kernel accepted the injected declaration"

variable {m : Type → Type} [Monad m] [MonadAtomic m] [MonadExcept Exception m] [MonadOptions m]

/-- **H1, H2: all or none.** Runs `x`; on an exception, or a new error logged without one, restores
the environment (declarations, recovery axioms, extension states). An exception is rethrown, and
the messages `x` logged before it are dropped (the exception says why); logged errors stay, with the
messages around them. With `cleap.test.injectFailure`, a kernel error is injected after `x`
succeeded, and rolled back like any other failure. -/
def atomically {α : Type} (x : m α) : m α := do
  let s ← MonadAtomic.save
  let inject := cleap.test.injectFailure.get (← getOptions)
  try
    let a ← MonadAtomic.withOpts innerOpts x
    let s' ← MonadAtomic.save
    unless (newErrors s.messages s'.messages).isEmpty do
      -- The logged errors report the failure; nothing of `x` survives them.
      MonadAtomic.restore s (messages := false)
      return a
    if inject then MonadAtomic.core injectKernelError
    return a
  catch e =>
    MonadAtomic.restore s (messages := true)
    throw e

/-- **H3: one unit that may fail alone.** Runs `x`; on an exception, or a new error logged without one,
restores the environment and the messages and returns the reason: the exception's message, or
`onError` of the first new error. With `cleap.test.injectFailureAt` equal to `label`, a kernel error
is injected after `x` succeeded. An interrupt is rethrown. -/
def attempt {α : Type} (label : Name) (x : m α)
    (onError : Message → MessageData := fun msg => msg.data) : m (Except MessageData α) := do
  let s ← MonadAtomic.save
  let inject := label != .anonymous && cleap.test.injectFailureAt.get (← getOptions) == label.toString
  try
    let a ← MonadAtomic.withOpts innerOpts x
    let s' ← MonadAtomic.save
    if let some msg := (newErrors s.messages s'.messages).head? then
      MonadAtomic.restore s (messages := true)
      return .error (onError msg)
    if inject then MonadAtomic.core injectKernelError
    return .ok a
  catch e =>
    if e.isInterrupt then throw e
    MonadAtomic.restore s (messages := true)
    return .error e.toMessageData

/-- Runs `x`, then restores the environment and the messages, whatever happens. -/
def dryRun {α : Type} (x : m α) : m α := do
  let s ← MonadAtomic.save
  try
    let a ← MonadAtomic.withOpts innerOpts x
    MonadAtomic.restore s (messages := true)
    return a
  catch e =>
    MonadAtomic.restore s (messages := true)
    throw e

/-- Runs `x`, then restores the environment, whatever happens; the messages stay. -/
def restoringEnv {α : Type} (x : m α) : m α := do
  let s ← MonadAtomic.save
  try
    let a ← x
    MonadAtomic.restore s (messages := false)
    return a
  catch e =>
    MonadAtomic.restore s (messages := false)
    throw e

/-- **A generator's checkpoint** (W2 of doc/TASK-E9.md): injects a kernel error when
`cleap.test.injectAt` names `point`, and does nothing otherwise. Called by the emitters after a
declaration (`"decl"`) and after a bundle (`"bundle"`) is added and recorded. -/
def checkpoint {m : Type → Type} [Monad m] [MonadOptions m] [MonadLiftT CoreM m] (point : String) :
    m Unit := do
  if cleap.test.injectAt.get (← getOptions) == point then
    (injectKernelError : CoreM Unit)

/-- Whether an emitter records the declaration `n`: always, unless `cleap.test.dropRecord` names it
(T1 of doc/TASK-E9.md). -/
def recordable {m : Type → Type} [Monad m] [MonadOptions m] (n : Name) : m Bool := do
  return cleap.test.dropRecord.get (← getOptions) != n.toString

end Cleap.Meta.Atomic
