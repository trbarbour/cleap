import Cleap.Meta.Ext
library_module generator

/-!
# Cleap.Meta.Provider: a derived lemma has one provider (step E13.2)

doc/TASK-E13.md S1–S4, with Fable's ruling of 21 December (`/mnt/project-files/e13/fable-ruling.md`).
A generator derives some lemmas on demand, under the name of the function they are about (the reference
form `Cleap.Std.add.toRef_rec` of the library's addition): a client that imports no module holding the
lemma derives it again. Lean 4.25 accepts two identical theorems from two imported modules and reports
the first importer as the declaring module, so which module "declares" such a lemma follows import order
(REPORT-E12 F1). Step E13 gives such a lemma one *provider*: a module that derives it and registers
itself, which clients import.

* **`#logic_provider n`** registers this module as the provider of `n`, a generated name declared and
  recorded here (`generatedExt` or `generatedProofExt`). Refused if a provider of `n` is visible: the
  first stays registered (S4). Declares nothing; all or none (`Cleap.Meta.Atomic.atomically`).
* **`#provider_check`** refuses, naming every module involved, each provided name that another module
  also derived (records in its own entries) or also registered (S3). It reads each module's own entries
  only, never `Environment.getModuleIdxFor?`, which names the first importer: so the message is the same
  in either import order. `Cleap.Bridge.AuditAll` runs it on the whole tree, and `lake exe coverage`
  makes the same check (`providerConflicts`).

A joint importer that runs no check is not refused there; CI's audit job is. If two derivations differ
in their statements, Lean's own import error ("already contains") comes first. Names derived in two
modules with no provider are not refused (REPORT-E13 lists those found).
-/

open Lean Elab Command

namespace Cleap.Meta.Provider

/-- **Provider registrations**: the names a module provides, in that module's entries. -/
initialize providerExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- The name of module index `i`, or this module for `none`. -/
def moduleName (env : Environment) : Option Nat → Name
  | some i => env.header.moduleNames[i]?.getD .anonymous
  | none => env.mainModule

/-- For each module (imported ones by index, then this one as `none`), its own entries of `ext`. -/
def perModule {α : Type} [Inhabited α] (env : Environment)
    (ext : SimplePersistentEnvExtension α (Array α)) : Array (Option Nat × Array α) := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out.push (some i, ext.getModuleEntries env i)
  return out.push (none, (ext.getEntries env).toArray)

/-- The modules whose own entries register `n` as provided. -/
def providersOf (env : Environment) (n : Name) : Array Name :=
  (perModule env providerExt).filterMap fun (i, es) =>
    if es.contains n then some (moduleName env i) else none

/-- **The competing providers** (S3): for each provided name, the sorted modules that register it or
record it as generated, when there is more than one. From each module's own entries only. -/
def providerConflicts (env : Environment) : Array (Name × Array Name × Array Name) := Id.run do
  let provided := (perModule env providerExt).foldl (init := (#[] : Array Name)) fun acc (_, es) =>
    es.foldl (fun acc n => if acc.contains n then acc else acc.push n) acc
  let gen := perModule env generatedExt
  let proof := perModule env generatedProofExt
  let mut out := #[]
  for n in provided.qsort Name.lt do
    let provs := (providersOf env n).qsort Name.lt
    let recs := ((gen ++ proof).filterMap fun (i, es) =>
      if es.contains n then some (moduleName env i) else none)
    let derivers := (recs.foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]).qsort Name.lt
    let all := (provs ++ derivers).foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]
    if all.size > 1 then out := out.push (n, provs, derivers)
  return out

/-- The refusal of one conflict, the same in any import order. -/
def conflictMessage (n : Name) (provs derivers : Array Name) : MessageData :=
  let ms (xs : Array Name) : MessageData := MessageData.joinSep (xs.toList.map fun m => m!"`{m}`") ", "
  m!"logic: `{n}` has more than one provider: registered as its provider in {ms provs}; derived (declared and recorded) in {ms derivers}. A derived lemma has one provider (step E13, S3): a module that needs it imports the provider instead of deriving it again"

syntax (name := logicProviderCmd) "#logic_provider " ident : command
syntax (name := providerCheckCmd) "#provider_check" : command

/-- `#logic_provider n`: this module provides `n` (S1, S4). -/
@[command_elab logicProviderCmd] def elabLogicProvider : CommandElab := fun stx =>
  Atomic.atomically do
    let n := stx[1].getId
    let env ← getEnv
    unless env.contains n do throwErrorAt stx[1] "#logic_provider: `{n}` is not declared"
    if env.getModuleIdxFor? n |>.isSome then
      throwErrorAt stx[1] "#logic_provider: `{n}` is declared in `{moduleName env (env.getModuleIdxFor? n |>.map (·.toNat))}`, not here: a provider derives the lemma itself"
    unless (generatedProofExt.getEntries env).contains n || (generatedExt.getEntries env).contains n do
      throwErrorAt stx[1] "#logic_provider: `{n}` is not recorded as generated here: a provider registers a lemma a generator derived"
    let provs := providersOf env n
    unless provs.isEmpty do
      throwErrorAt stx[1] "#logic_provider: `{n}` already has a provider, {MessageData.joinSep (provs.toList.map fun m => m!"`{m}`") ", "}, which stays registered (S4 of doc/TASK-E13.md)"
    modifyEnv fun env => providerExt.addEntry env n

/-- `#provider_check`: every provided name is derived by its provider only (S3). -/
@[command_elab providerCheckCmd] def elabProviderCheck : CommandElab := fun _ => do
  let env ← getEnv
  let cs := providerConflicts env
  if cs.isEmpty then
    logInfo m!"provider check: each provided name is derived by its provider only"
  else
    throwError (MessageData.joinSep (cs.toList.map fun (n, p, d) => conflictMessage n p d) "\n")

end Cleap.Meta.Provider
