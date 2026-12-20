import Cleap.Meta.Capability
import Cleap.Std.Prod
import Cleap.Bridge.PairEnvKit

/-!
# Cleap.Tests.E10RogueBridge: a bridge-class instance on an owned lift outside its bridge part (step E10.4, T5)

doc/TASK-E10.md A6, T5. A negative fixture (`Audit/Inventory.lean`, `fixtureModules`): it exports an
instance of the **bridge** class `Cleap.Bridge.PairEnvKit.HoleScalar` for the owned lift `Prod.L`,
from a module that is neither one of the product owner's modules nor its listed bridge part
(`Cleap.Bridge.PairEnvKit`). The owner rule as amended by step G6 (A6: the two checks are conjunctive,
the bridge part is listed explicitly) refuses it, and the scan names the class's kind. A competing
instance like this one would change which hole reading a client's readers get. Kept out of the main
environment, so the production scan doesn't meet it.
-/

namespace Cleap.Tests.E10RogueBridge

open Cleap.Bridge.PairEnvKit (HoleScalar)

/-- T5: the owner's pair instance, re-exported from outside the bridge part, at low priority. -/
instance (priority := low) rogueHolePair {α₁ α₂ β₁ β₂ : Type} {a b : Cleap.Source.Ty}
    [KicsLean.Semantics α₁ β₁] [KicsLean.Semantics α₂ β₂] [Cleap.Bridge.Faithful β₁ a]
    [Cleap.Bridge.Faithful β₂ b] [HoleScalar α₁ β₁ a] [HoleScalar α₂ β₂ b] :
    HoleScalar (Prod.L α₁ α₂) (β₁ × β₂) (.pair a b) :=
  Cleap.Bridge.PairEnvKit.instHolePair

/--
error: owner scan: 102 instances of library classes on owned lifts (100 runtime, 2 bridge), 1 outside their owner (J4 of doc/TASK-E5.md)
OUTSIDE THE OWNER: `Cleap.Tests.E10RogueBridge.rogueHolePair`, a global instance of the bridge class `Cleap.Bridge.PairEnvKit.HoleScalar` for the owned lift `Prod.L`, from the module `Cleap.Tests.E10RogueBridge`
-/
#guard_msgs in
#logic_owner_scan

end Cleap.Tests.E10RogueBridge
