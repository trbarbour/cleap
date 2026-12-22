import Cleap.Meta.Capability
import Audit.Library

/-!
# Audit.OwnerParts: the owners' bridge parts against the list (step I9, Fable's ruling)

Until step I9 the owner scan (`Cleap.Meta.ownerScan`) checked that each owner's listed bridge part is a
reusable-bridge module of the inventory, by reading the list. The scan now reads each module's own fact
and checks only the bridge parts the environment imports; the static check against the list, for every
owner, is here, at the leaf (in `Audit.Contract` until step I14.4, whose fixtures it made read the list).
-/

open Lean

namespace Audit.Contract

/-- The listed bridge parts of the owners that are not reusable-bridge modules of the list. -/
def bridgePartsNotBridge : List (Name × Name) :=
  Cleap.Meta.liftOwners.flatMap fun o =>
    (o.bridgeModules.filter fun m => !Cleap.Meta.Inventory.bridgeModules.any (·.1 == m)).map (o.type, ·)

run_meta do
  for (t, m) in bridgePartsNotBridge do
    logError m!"owner scan: `{m}`, listed as the bridge part of the owner of `{t}`, is not a reusable-bridge module of the inventory (step G6.3, checked here since step I9)"

end Audit.Contract
