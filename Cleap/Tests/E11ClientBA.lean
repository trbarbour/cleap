import Cleap.Tests.E11RogueNumber
import Cleap.Bridge.PeanoBridge

/-!
# Cleap.Tests.E11ClientBA: a client importing the owner's bridge part and a competing instance (the competing instance first) (step E11.2, T2)

doc/TASK-E11.md D4, T2. A negative fixture (`Audit/Inventory.lean`, `fixtureModules`). It imports the
number owner's bridge part `Cleap.Bridge.PeanoBridge` and the fixture `Cleap.Tests.E11RogueNumber`,
which exports a competing `HoleScalar` instance on `N.L`, the competing instance first. Which instance a reader gets then
depends on the import order (shown below), so the owner scan refuses the competing one, naming it, in
this order as in the other (`Cleap.Tests.E11ClientAB`). Only then was step E10's interim pin of the two
bridge instances on `N.L` dropped (D4).
-/

namespace Cleap.Tests.E11ClientBA

/-- The `HoleScalar` instance on `N.L` that instance resolution picks in this client: the owner's here,
the competing one in `Cleap.Tests.E11ClientAB` (the other import order). -/
def picked : Cleap.Bridge.PairEnvKit.HoleScalar Cleap.Std.N.L Cleap.Std.N .nat := inferInstance

/-- info: Cleap.Bridge.PeanoBridge.instHoleScalarN -/
#guard_msgs in
run_meta do
  let some v := (← Lean.getEnv).find? `Cleap.Tests.E11ClientBA.picked |>.bind (·.value?) | unreachable!
  Lean.logInfo m!"{v.getAppArgs.back!.getAppFn.constName?.getD .anonymous}"

/--
error: owner scan: 105 instances of library classes on owned lifts (101 runtime, 4 bridge), 2 outside their owner (J4 of doc/TASK-E5.md)
OUTSIDE THE OWNER: `Cleap.Tests.E11RogueNumber.rogueEmbed`, a global instance of the runtime class `KicsLean.Embed` for the owned lift `Cleap.Std.N.L`, from the module `Cleap.Tests.E11RogueNumber`
OUTSIDE THE OWNER: `Cleap.Tests.E11RogueNumber.rogueHoleN`, a global instance of the bridge class `Cleap.Bridge.PairEnvKit.HoleScalar` for the owned lift `Cleap.Std.N.L`, from the module `Cleap.Tests.E11RogueNumber`
-/
#guard_msgs in
#logic_owner_scan

end Cleap.Tests.E11ClientBA
