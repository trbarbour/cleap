import Audit.Contract
import Cleap.Bridge.E8SpecClient

/-!
# Step E8.5: exceptions to the two-provider check carry evidence (T5 of doc/TASK-E8.md)

H8: a declared specialisation carries two distinct providers, a reason, a minimal client that selects
the intended provider (checked by elaboration in the client's module, read off its value here), a
test under the combined imports (this module, which imports the client's and the providers' modules
with the audit), and, where the providers' executable operations differ, an explicit choice or a
preservation theorem. An exception without these fails C9. The contracts of `Cleap.Std.Contract`
declare no exception (the list stays empty); these are fixtures on the classes of
`Cleap.Bridge.E8SpecProviders`, checked by the pure part of C9 and by `specialisationEvidence`.
-/

namespace Cleap.Bridge.E8Spec

open Lean Meta Elab Command Audit.Contract Cleap.Std.Contract

/-- The test under the combined imports: resolution here, with the audit and everything above. -/
def combined : E8C (List Nat) := inferInstance

def combinedD : E8D (List Nat) := inferInstance

/-- A fixture contract of one row with the fixture's providers. -/
def contractOf (sp : Specialisation) : LiftContract :=
  { lift := `E8.L, owner := `Cleap.Bridge.E8SpecProviders,
    rows := [{ capability := "fixture", classes := [`Cleap.Bridge.E8Spec.E8C], specialisations := [sp] }] }

/-- Every C9 finding of an exception: the pure part (what is given) and the environment's. -/
def c9 (sp : Specialisation) (cls : Name := `Cleap.Bridge.E8Spec.E8C) : MetaM (List String) := do
  let insts : List InstFact := [⟨sp.general, cls, []⟩, ⟨sp.special, cls, []⟩]
  let pure := (contractViolations (contractOf sp) insts (fun _ _ => true) (fun _ => true)
    (fun _ _ => true)).filter (·.startsWith "C9 ")
  return pure ++ (← specialisationEvidence `E8.L "fixture" cls sp)

def n (s : String) : Name := `Cleap.Bridge.E8Spec ++ s.toName

/-- The complete exception: both clients select `special`; the data fields differ, and the explicit
choice is named. -/
def complete : Specialisation :=
  { general := n "general", special := n "special", reason := "a faster `op` at `List Nat`"
    client := some (n "clientRight"), combined := some (n "combined")
    agreement := some (n "chooseSpecial") }

/-- info: [] -/
#guard_msgs in
run_meta logInfo m!"{← c9 complete}"

-- T5, first failure: an exception lacking a minimal client.
/--
info: [C9 E8.L, row `fixture`: the specialisation `Cleap.Bridge.E8Spec.special` of `Cleap.Bridge.E8Spec.general` has no minimal client (a definition, in a module importing only the providers, whose value instance resolution chose)]
-/
#guard_msgs in
run_meta logInfo m!"{← c9 { complete with client := none }}"

-- T5, second failure: a minimal client that selects the other provider.
/--
info: [C9 E8.L, row `fixture`: the specialisation `Cleap.Bridge.E8Spec.special` of `Cleap.Bridge.E8Spec.general`: its minimal client `Cleap.Bridge.E8Spec.clientWrong` selects `Cleap.Bridge.E8Spec.general`, not the intended provider `Cleap.Bridge.E8Spec.special`]
-/
#guard_msgs in
run_meta logInfo m!"{← c9 { complete with client := some (n "clientWrong") }}"

-- The operations differ at the special head (`op`: 0 and 1): without the explicit choice or a
-- preservation theorem, the exception fails.
/--
info: [C9 E8.L, row `fixture`: the specialisation `Cleap.Bridge.E8Spec.special` of `Cleap.Bridge.E8Spec.general`: the data fields [op] differ at the special head; name the explicit choice at the use or the preservation theorem (`agreement`)]
-/
#guard_msgs in
run_meta logInfo m!"{← c9 { complete with agreement := none }}"

-- A test "under the combined imports" in the client's own module doesn't import the client's
-- module; a minimal client in this module imports more than the providers.
/--
info: [C9 E8.L, row `fixture`: the specialisation `Cleap.Bridge.E8Spec.special` of `Cleap.Bridge.E8Spec.general`: its minimal client's module `Cleap.Bridge.E8SpecTests` imports more of the project than the providers' modules: [Audit.Contract, Cleap.Bridge.E8SpecClient]]
-/
#guard_msgs in
run_meta logInfo m!"{← c9 { complete with client := some (n "combined") }}"

-- Two providers that agree on every data field need no agreement.
/-- info: [] -/
#guard_msgs in
run_meta do
  let sp : Specialisation := {
    general := n "generalD", special := n "specialD", reason := "same `op`",
    client := some (n "clientRightD"), combined := some (n "combinedD") }
  logInfo m!"{← c9 sp `Cleap.Bridge.E8Spec.E8D}"

/-- The contracts of the owners declare no exception (acceptance 2 of doc/TASK-E8.md). -/
example : (Cleap.Std.Contract.all.flatMap fun c => c.rows.flatMap (·.specialisations)).length = 0 := rfl

end Cleap.Bridge.E8Spec
