import Cleap.Meta.Provider
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Cleap.Bridge.E5Fixtures.Provider: registration and rollback of the provider commands (steps E13.2, E14.3)

doc/TASK-E13.md S3, S4. `#logic_provider` and `#provider_check` declare nothing and record nothing in
the generators' extensions: the registration check reports nothing added. `#logic_provider` writes one
provider entry, all or none: an injected failure after it leaves nothing, and the retry registers. A
second registration of a name that has a visible provider is refused, and the first stays (S4).

The guard on the commands that use a provided lemma (`elabProviderGuard`, step E14.3) declares nothing:
with no competing providers in sight it falls through to the command's own elaborator. Its refusals,
which leave nothing, are in `Cleap.Tests.E14UseAB` and `Cleap.Tests.E14UseBA`.
-/

namespace Cleap.Bridge.E5Fixtures.Provider

/-- Declares `n : True` and records it as generated here: a stand-in for a derived lemma. -/
def declareDerived (n : Lean.Name) : Lean.MetaM Unit := do
  let t : Lean.TheoremVal := { name := n, levelParams := [], type := Lean.mkConst ``True, value := Lean.mkConst ``True.intro }
  Lean.addDecl (.thmDecl t)
  Cleap.Meta.recordGeneratedProofs #[n]

run_meta declareDerived `Cleap.Bridge.E5Fixtures.Provider.derived

/--
info: rollback: command `Cleap.Meta.Provider.elabLogicProvider`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.Provider.elabLogicProvider in
#logic_provider Cleap.Bridge.E5Fixtures.Provider.derived

-- The check restores the environment after its retry: register for real, then again. S4: the second
-- registration is refused; the first stays.
#logic_provider Cleap.Bridge.E5Fixtures.Provider.derived

/--
error: #logic_provider: `Cleap.Bridge.E5Fixtures.Provider.derived` already has a provider, `Cleap.Bridge.E5Fixtures.Provider`, which stays registered (S4 of doc/TASK-E13.md)
-/
#guard_msgs in
#logic_provider Cleap.Bridge.E5Fixtures.Provider.derived

/-- info: [Cleap.Bridge.E5Fixtures.Provider] -/
#guard_msgs in
run_meta Lean.logInfo m!"{Cleap.Meta.Provider.providersOf (← Lean.getEnv) `Cleap.Bridge.E5Fixtures.Provider.derived}"

-- Refusals of a name not declared here, and of one not recorded as generated.
/--
error: #logic_provider: `Nat.add_comm` is declared in `Init.Data.Nat.Basic`, not here: a provider derives the lemma itself
-/
#guard_msgs in
#logic_provider Nat.add_comm

theorem plain : True := trivial

/--
error: #logic_provider: `Cleap.Bridge.E5Fixtures.Provider.plain` is not recorded as generated here: a provider registers a lemma a generator derived
-/
#guard_msgs in
#logic_provider Cleap.Bridge.E5Fixtures.Provider.plain

run_meta declareDerived `Cleap.Bridge.E5Fixtures.Provider.derived2

/--
info: registration: command `Cleap.Meta.Provider.elabLogicProvider`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.Provider.elabLogicProvider in
#logic_provider Cleap.Bridge.E5Fixtures.Provider.derived2

/--
info: provider check: each provided name is derived by its provider only
---
info: registration: command `Cleap.Meta.Provider.elabProviderCheck`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.Provider.elabProviderCheck in
#provider_check

/--
info: registration: command `Cleap.Meta.Provider.elabProviderGuard`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.Provider.elabProviderGuard in
example : True := trivial

end Cleap.Bridge.E5Fixtures.Provider
