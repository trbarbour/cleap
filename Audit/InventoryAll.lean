import Audit.Inventory
import Audit.InventoryExamples

/-!
# Audit.InventoryAll: the inventory with its examples (step I43)

`Audit.Inventory` holds the hand lists and the checks. The examples are in `Audit.InventoryExamples`, which the build
writes from `Audit/examples/` with a program that compiles `Audit.Inventory`, so what needs both is here.
-/

namespace Audit.Inventory

open Lean Cleap.Meta.Inventory

/-- The whole inventory, with the examples compiled into it: what `lake exe audit` and `lake exe coverage` read. -/
def inventory : List (Name × Category × String) := inventoryOf exampleModules

/-- **The main environment**: every module of the inventory except the fixtures and the modules
loaded on their own. All of them load together; the coverage check (H6) and rule R9 of
`lake exe audit` read it (E4.3b). -/
def mainEnvironment : List Name :=
  let skip : NameSet := (fixtureModules ++ separateModules).foldl (fun s (m, _) => s.insert m) {}
  (inventory.map (·.1)).filter (!skip.contains ·)

end Audit.Inventory
