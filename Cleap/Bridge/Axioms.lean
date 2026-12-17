import Cleap.Bridge.ExtractTests
import Cleap.Bridge.Capability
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

/-! Step S3 (doc/TASK-S3.md, C4, G3): S2's queries restated about `source% q`. -/

/-- info: 'Cleap.Bridge.e1b_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms e1b_source

/-- info: 'Cleap.Bridge.e1p_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms e1p_source

/-- info: 'Cleap.Bridge.e2b_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms e2b_source

/-- info: 'Cleap.Bridge.e3_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms e3_source

/-- info: 'Cleap.Bridge.e5_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms e5_source
/-- info: 'Cleap.Bridge.e1p_sourceRaw' depends on axioms: [propext] -/
#guard_msgs in #print axioms e1p_sourceRaw
/-- info: 'Cleap.Bridge.e5_sourceRaw' depends on axioms: [propext] -/
#guard_msgs in #print axioms e5_sourceRaw

/-- info: 'Cleap.Bridge.SourceLevelRaw.of_obs_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevelRaw.of_obs_iff

/-- info: 'Cleap.Bridge.SourceLevel.of_obs_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevel.of_obs_iff

/-- info: 'Cleap.Bridge.SourceLevel.of_raw' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevel.of_raw

/-- info: audit: 116 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 116 none; 290 generated proofs, structural, executable, profiles: 165 none, 125 propext + Quot.sound -/
#guard_msgs in
#audit_generated

end Cleap.Bridge
