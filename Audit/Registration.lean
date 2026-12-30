import Audit.Library
import Audit.RegistrationCheck

/-!
# Audit.Registration: the generator's entry points, of the whole project (step E5.1; apart since step I14.4)

The project's policy for `Audit.RegistrationCheck`: which modules are the generator's, from the library
list, and the commands that judge the whole enumeration by it. `#registration_complete` runs once, in
`Cleap/Bridge/E9Tests.lean`, which imports every fixture. A fixture runs `#registration_check` and
imports only `Audit.RegistrationCheck`, so an entry added to the library list doesn't rebuild it. What a
fixture's imports omit is still found here: a generator module that this environment doesn't import, or an
entry point that no fixture checked, is a fault (C3).
-/

open Lean Elab Command Meta

namespace Audit.Registration

/-! ## The project's generator modules -/

/-- The audit's own modules: their commands (`#audit_generated`, `#axiom_profile`, …) judge the
generator's output and are not a generator. Excluded by module (Fable's ruling, 5); the fixtures show
two of them add nothing. -/
def auditModules : List Name := [`Cleap.Meta.Audit, `Cleap.Meta.AuditChecks]

/-- **Generator modules outside the library list** (step E9.1, doc/TASK-E9.md): the module inventory
classifies them with the examples, since they build on the joint readers, which are not in the
library's reusable bridge; their commands emit declarations all the same. `#logic_pair_source` and
`#logic_pair_shape` (`Cleap.Meta.PairEnvEmit`), and the pair route of the three graph requests
(`Cleap.Bridge.GraphGenPair`, step G4). `#registration_scope` fails on a module that declares an entry
point, is named like a generator module (`isGeneratorNamed`), and is in neither list.

Since step G6.3 the joint readers, `Cleap.Meta.PairEnvEmit` and `Cleap.Bridge.GraphGenPair` are
reusable-bridge modules of the library list, so their entry points are the generator's. What remains is
step R1's rule-table generator, which builds on an example, and the commands of steps M19, LU4 and M184A (in M191A's file), which build on that. -/
def exampleGeneratorModules : List Name := [`Cleap.Bridge.M191Explain, `Cleap.Bridge.M19Confirm, `Cleap.Bridge.NegFind, `Cleap.Bridge.NegTableGen]

/-- The modules whose entry points are the generator's: generator and bridge modules of the library
list (the bridge holds the pairing, `Cleap.Meta.PairGen`), minus the audit's and the foundation
(`Cleap.Category`, step I9: its one command, `library_module`, states the module's own category and
emits no declaration, shown by `Audit/InventoryTests.lean`), and the generator modules outside the
library list (`exampleGeneratorModules`). -/
def generatorModuleSet : NameSet :=
  let lib := Cleap.Meta.Inventory.libraryEntries.foldl (init := {}) fun s (m, c, _) =>
    if (c == .generator || c == .bridge) && !auditModules.contains m &&
        !(Cleap.Meta.Inventory.foundationModules.any (·.1 == m)) then s.insert m else s
  exampleGeneratorModules.foldl (·.insert ·) lib

/-- **The enumeration (J3)** over the project's generator modules. -/
def entryPoints : CoreM (Array EntryPoint) := entryPointsIn generatorModuleSet

/-- **The scope of the enumeration** (step E9.1), of the project's generator modules. -/
def outOfScope : CoreM (List (Name × Name)) := outOfScopeOf generatorModuleSet auditModules

/-! ## The commands -/

/-- `#registration_entry_points`: lists the generator's entry points (J3). -/
elab "#registration_entry_points" : command => do
  let es ← liftCoreM entryPoints
  logInfo m!"{es.size} entry points:\n{MessageData.joinSep (es.toList.map fun (k, n) => m!"  {k.describe} {n}") "\n"}"

/-- `#registration_scope`: every imported module named like a generator module that declares an entry
point is enumerated (step E9.1); a module outside `generatorModuleSet` and `auditModules` fails it,
named with what it declares. -/
elab "#registration_scope" : command => do
  let out ← liftCoreM outOfScope
  unless out.isEmpty do
    throwError "registration: {out.length} entry point(s) in modules named like generator modules and outside the enumeration (add the module to `exampleGeneratorModules`, or to the library list):\n{"\n".intercalate (out.map fun (m, n) => s!"  {m}: {n}")}"
  -- Count-free (integration rule I1, doc/CHECKS.md): the list `exampleGeneratorModules` is the code.
  logInfo m!"registration: every imported module of `Cleap.Meta` and every `Cleap.Bridge.*Gen*` module that declares an entry point is enumerated"

/-- `#registration_complete`: every entry point has a passing check, every check names an entry point,
and every known gap was met (J3, C3). -/
elab "#registration_complete" : command => do
  let es ← liftCoreM entryPoints
  let env ← getEnv
  -- The enumeration sees only the modules this environment imports: each generator module must be
  -- among them, or a generator added in a module the fixtures don't import would go unseen (J3).
  let absent := (generatorModuleSet.toList.filter (!env.header.moduleNames.contains ·)).mergeSort
    (fun a b => a.toString ≤ b.toString)
  let errs := absent.map (fun m =>
      s!"J3: the generator module `{m}` is not imported here, so its entry points are not enumerated: import it in the registration fixtures") ++
    missingChecks es (checkedExt.getState env) knownUnrecorded (knownSeenExt.getState env).toList
  unless errs.isEmpty do throwError "registration: {errs.length} fault(s)\n{"\n".intercalate errs}"
  -- Count-free (integration rule I1): the enumeration is computed, so a total is a whole-tree fact.
  if es.isEmpty then throwError "registration: no entry points enumerated, so nothing was checked"
  logInfo m!"registration: every entry point of the generator has a passing registration fixture; every known unrecorded declaration met"

end Audit.Registration
