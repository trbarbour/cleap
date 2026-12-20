import Cleap.Meta.Capability
import Cleap.Std.Prod
import Cleap.Std.ProdBranch

/-!
# Cleap.Tests.E5RogueInstance: an instance on an owned lift outside its owner (step E5.2, C4)

A negative fixture (`Audit/Inventory.lean`, `fixtureModules`): it exports a low-priority `NonDet`
instance for the owned lift `Prod.L`, used by no claim, and a scoped one. Y7's check (B7) would not
see either, since no claim selects them; the owner scan (`#logic_owner_scan`, and `lake exe coverage
--owner-scan`, `scripts/test-checks.sh`) flags both, naming the instance and its module. The
fixture is kept out of the main environment, so the production scan doesn't meet it.
-/

namespace Cleap.Tests.E5RogueInstance

/-- C4: an unused instance of a runtime class for `Prod.L`, exported from outside the owner. -/
instance (priority := low) rogueNonDet {α β : Type} : KicsLean.NonDet (Prod.L α β) :=
  Prod.L.instNonDet

/-- A scoped one: active wherever the namespace is opened, so also flagged, and told apart. -/
scoped instance (priority := low) rogueScoped {α β : Type} : KicsLean.NonDet (Prod.L α β) :=
  Prod.L.instNonDet

/-- A reducible alias of an owned lift: an instance on it is an instance on `Prod.L`. -/
abbrev PairAlias := Prod.L Nat Nat

/-- Flagged through the alias (the scan normalises the class's arguments). -/
instance (priority := low) rogueAlias : KicsLean.NonDet PairAlias := Prod.L.instNonDet

/--
error: owner scan: 28 instances of library classes on owned lifts (28 runtime, 0 bridge), 3 outside their owner (J4 of doc/TASK-E5.md)
OUTSIDE THE OWNER: `Cleap.Tests.E5RogueInstance.rogueAlias`, a global instance of the runtime class `KicsLean.NonDet` for the owned lift `Prod.L`, from the module `Cleap.Tests.E5RogueInstance`
OUTSIDE THE OWNER: `Cleap.Tests.E5RogueInstance.rogueNonDet`, a global instance of the runtime class `KicsLean.NonDet` for the owned lift `Prod.L`, from the module `Cleap.Tests.E5RogueInstance`
OUTSIDE THE OWNER: `Cleap.Tests.E5RogueInstance.rogueScoped`, a scoped (namespace `Cleap.Tests.E5RogueInstance`) instance of the runtime class `KicsLean.NonDet` for the owned lift `Prod.L`, from the module `Cleap.Tests.E5RogueInstance`
-/
#guard_msgs in
#logic_owner_scan

end Cleap.Tests.E5RogueInstance
