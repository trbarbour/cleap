import Cleap.Bridge.ExtractTests
import Cleap.Meta.Audit

/-!
# Cleap.Bridge.Axioms: pinned assumptions of step S2 (doc/TASK-S2.md, A)

Every headline theorem uses at most `propext` and `Quot.sound` (L13). `#guard_msgs` makes any
new axiom fail the build. The generated code of the bridge's queries passes the
generated-code audit (D29), pinned at the end.
-/

namespace Cleap.Bridge

/-- info: 'Cleap.Bridge.IsCase.sem' does not depend on any axioms -/
#guard_msgs in #print axioms IsCase.sem

/-- info: 'Cleap.Bridge.sem_coin' does not depend on any axioms -/
#guard_msgs in #print axioms sem_coin

/-- info: 'Cleap.Bridge.p1' depends on axioms: [propext] -/
#guard_msgs in #print axioms p1

/-- info: 'Cleap.Bridge.p1p' depends on axioms: [propext] -/
#guard_msgs in #print axioms p1p

/-- info: 'Cleap.Bridge.p2' depends on axioms: [propext] -/
#guard_msgs in #print axioms p2

/-- info: 'Cleap.Bridge.p3' depends on axioms: [propext] -/
#guard_msgs in #print axioms p3

/-- info: 'Cleap.Bridge.p4' depends on axioms: [propext] -/
#guard_msgs in #print axioms p4

/-- info: 'Cleap.Bridge.m1_e1pLost_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms m1_e1pLost_fails

/-- info: 'Cleap.Bridge.m1_e1bLost_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms m1_e1bLost_fails

/-- info: 'Cleap.Bridge.m2_e2bShared_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_e2bShared_fails

/-- info: 'Cleap.Bridge.m3_e3Eager_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms m3_e3Eager_fails

/-- info: 'Cleap.Bridge.ExtractTests.p1_decl' depends on axioms: [propext] -/
#guard_msgs in #print axioms ExtractTests.p1_decl

/-- info: audit: 69 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 69 none; 151 generated proofs, structural, executable, profiles: 131 none, 20 propext + Quot.sound -/
#guard_msgs in
#audit_generated

end Cleap.Bridge
