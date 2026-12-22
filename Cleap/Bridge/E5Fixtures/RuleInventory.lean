import Cleap.Bridge.NegTableGen
import Cleap.Bridge.E8Rollback
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.E5Fixtures.RuleInventory: registration and rollback fixtures of the inventory commands

Step A5 (doc/TASK-A5.md A5.1). `#logic_rule_inventory` and `#logic_rule_inventory_check` print and
check; they emit no declaration. Their registration fixtures record that (`recorded 0`), and the
injected-failure test with a retry finds nothing to roll back. The inventory's checked-in copy and
T1 are in `Cleap/Bridge/A5Tests.lean`.
-/

namespace Cleap.Bridge.E5Fixtures.RuleInventory

/-- A scratch type with one constructor. -/
inductive OneRule where
  | leaf

-- The inventory's text is pinned once, in `Cleap/Bridge/A5Tests.lean`; here only that the
-- registration check passes (an error would fail the `#guard_msgs`).
#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicRuleInventory in
#logic_rule_inventory

#guard_msgs (drop info) in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicRuleInventory in
#logic_rule_inventory

/--
info: #logic_rule_inventory: every constructor of `Cleap.Bridge.E5Fixtures.RuleInventory.OneRule` has a row (1)
---
info: registration: command `Cleap.Bridge.NegTableGen.elabLogicRuleInventoryCheck`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicRuleInventoryCheck in
#logic_rule_inventory_check OneRule [OneRule.leaf]

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicRuleInventoryCheck`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicRuleInventoryCheck in
#logic_rule_inventory_check OneRule [OneRule.leaf]

end Cleap.Bridge.E5Fixtures.RuleInventory
