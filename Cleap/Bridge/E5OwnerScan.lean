import Cleap.Meta.Capability
import Cleap.Std.Prod
import Cleap.Std.ProdBranch
import Cleap.Std.Bool

/-!
# Cleap.Bridge.E5OwnerScan: the owner scan on local instances (step E5.2, C5)

An instance local to a test section is reported as local and not flagged: it can't reach another
client (J4). After the section it is no instance at all, and the scan finds nothing outside the
owners. The exported case (C4) is the fixture `Cleap.Tests.E5RogueInstance`; the scan of the main
environment (C6) is `lake exe coverage`.
-/

namespace Cleap.Bridge.E5OwnerScan

section
/-- C5: the same instance as C4's, local to this section. -/
local instance (priority := low) localNonDet {α β : Type} : KicsLean.NonDet (Prod.L α β) :=
  Prod.L.instNonDet

/--
info: owner scan: 63 instances of library classes on owned lifts (63 runtime, 0 bridge), 0 outside their owner
local, not flagged: `Cleap.Bridge.E5OwnerScan.localNonDet`, a local instance of the runtime class `KicsLean.NonDet` for the owned lift `Prod.L`, from the module `Cleap.Bridge.E5OwnerScan`
-/
#guard_msgs in
#logic_owner_scan
end

-- After the section the declaration is no instance: nothing local, nothing outside the owners.
/--
info: owner scan: 62 instances of library classes on owned lifts (62 runtime, 0 bridge), 0 outside their owner
-/
#guard_msgs in
#logic_owner_scan

end Cleap.Bridge.E5OwnerScan
