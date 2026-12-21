import Cleap.Bridge.OpenPaired
import Cleap.Meta.AuditChecks

/-!
# Cleap.Bridge.AxiomsOpen: pinned assumptions of step S3's open pairings (doc/TASK-S3.md)

B1–B3 and M4 use at most `propext` and `Quot.sound` (L13). `Quot.sound` enters through the
runtime's lemmas about `=:=` and `ensure` (`unify_sound`, `ensure.L_sound`), as in step R1. The
generated code of this module's closure passes the generated-code audit (D29), pinned at the
end; the one generated declaration with `propext + Quot.sound` is in the tests' closure
already (`Cleap/Tests/SumTo.lean` pins the same).
-/

namespace Cleap.Bridge

/-- info: 'Cleap.Bridge.OpenPaired.b1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenPaired.b1

/-- info: 'Cleap.Bridge.OpenPaired.b2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenPaired.b2

/-- info: 'Cleap.Bridge.OpenPaired.b3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenPaired.b3

/-- info: 'Cleap.Bridge.OpenPaired.u6q_no_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenPaired.u6q_no_answer

/-- info: 'Cleap.Bridge.OpenPaired.m4' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenPaired.m4

/-- info: 'Cleap.Bridge.OpenPaired.m4_wellTyped' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenPaired.m4_wellTyped

/-- info: 'Cleap.Bridge.OpenPaired.b1_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenPaired.b1_raw

/-- info: 'Cleap.Bridge.OpenPaired.x1_pred' does not depend on any axioms -/
#guard_msgs in #print axioms OpenPaired.x1_pred

/--
info: audit: 190 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 189 none, 1 propext + Quot.sound; 614 generated proofs, structural, executable, profiles: 195 none, 419 propext + Quot.sound
-/
#guard_msgs in
#audit_generated

end Cleap.Bridge
