import Cleap.Bridge.V5Client
import Cleap.Bridge.V7Client
import Cleap.Bridge.E3Census

/-!
# Cleap.Bridge.E3Isolation: the two fresh clients, recorded (step E3.4, test C3)

doc/TASK-E3.md C3. Step V5's client (`Cleap.Bridge.V5Client`) and step V7's client
(`Cleap.Bridge.V7Client`) are each a module that imports the library only (`Cleap.Meta.PairGen`).
Their census (`Cleap.Bridge.E3Census`: for each declaration, the hash of its type, the instances
it names and its axioms) is recorded here, for `Cleap.Bridge.E3Company` to compare with (C4).

The census of both clients was also computed on the tree before step E3 (`main` at the merge of
step B6) and is the same: REPORT-E3, C3.
-/

namespace Cleap.Bridge.E3Isolation

/-- info: E3 census of Cleap.Bridge.V5Client under Cleap.Bridge.V5Client: 105 declarations -/
#guard_msgs in
#e3_record v5 for Cleap.Bridge.V5Client in Cleap.Bridge.V5Client

/-- info: E3 census of Cleap.Bridge.V7Client under Cleap.Bridge.V7Client: 203 declarations -/
#guard_msgs in
#e3_record v7 for Cleap.Bridge.V7Client in Cleap.Bridge.V7Client

end Cleap.Bridge.E3Isolation
