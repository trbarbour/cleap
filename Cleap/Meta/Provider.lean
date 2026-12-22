import Cleap.Meta.PairGen
library_module bridge

/-!
# Cleap.Meta.Provider: a derived lemma has one provider (steps E13.2, E14.3)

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

* **At the first command that uses the name** (step E14.3, doc/TASK-E14.md S3): in a module that sees
  competing providers, a pairing command, `#logic_derive_claims` or a declaration whose new constants
  use the name is refused with the same message, and leaves nothing (`elabProviderGuard`). A module that
  imports competing providers and uses neither is not refused: importing never is, since that would
  also stop the audit that explains the conflict (D42).

A use the guard doesn't see (`#check`, `example`, `run_meta`, a `mutual` block: no constant of a guarded
command) is left to the audit job's check and to coverage. If two derivations differ in their
statements, Lean's own import error ("already contains") comes first. A name derived in two modules
with no provider is coverage's matter: allowed only by a listed exception (`Audit/Coverage.lean`,
`derivedTwiceExceptions`, step E14.1).

A bridge module since step E14.3: the guard is attached to the pairing commands' syntax
(`Cleap.Meta.PairGen`), which a module of the generator proper may not import.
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

/-- Set while `elabProviderGuard` runs the command it guards, so that the inner run falls through. -/
register_option cleap.provider.guarded : Bool := {
  defValue := false
  descr := "internal (step E14.3): the command is already run by the guard against competing providers"
}

/-- The first constant, in name order, that `env` has and `before` lacks and that uses one of `names`,
with the name it uses. -/
def firstConsumer? (before env : Environment) (names : Array Name) : Option (Name × Name) :=
  env.constants.map₂.foldl (init := none) fun best c ci =>
    if before.contains c || best.any (fun (b, _) => !c.lt b) then best
    else
      let used := ci.getUsedConstantsAsSet
      match names.find? used.contains with
      | some n => some (c, n)
      | none => best

/-- **The check at the consuming command** (step E14.3, S3 of doc/TASK-E14.md). Tried before the
command's own elaborator. With no competing providers in sight it falls through, so the command runs
unchanged. Otherwise it runs the command and refuses it, all or none, if a constant the command added
uses a name with competing providers. Declares nothing itself. -/
@[command_elab Cleap.Meta.PairGen.logicPairing, command_elab Cleap.Meta.PairGen.logicPairingSnd,
  command_elab Cleap.Meta.PairGen.logicPairingCmpF, command_elab Cleap.Meta.PairGen.logicDeriveClaims,
  command_elab Lean.Parser.Command.declaration]
def elabProviderGuard : CommandElab := fun stx => do
  if cleap.provider.guarded.get (← getOptions) then throwUnsupportedSyntax
  let before ← getEnv
  let cs := providerConflicts before
  if cs.isEmpty then throwUnsupportedSyntax
  Atomic.atomically do
    withScope (fun sc => { sc with opts := cleap.provider.guarded.set sc.opts true }) (elabCommand stx)
    if let some (c, n) := firstConsumer? before (← getEnv) (cs.map (·.1)) then
      if let some (_, provs, derivers) := cs.find? (·.1 == n) then
        throwError m!"{conflictMessage n provs derivers}. Refused here because `{c}` uses it"

end Cleap.Meta.Provider
