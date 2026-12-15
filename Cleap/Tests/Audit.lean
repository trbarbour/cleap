import Cleap.Meta.Audit
import Cleap.Tests.Sharing
import Cleap.Tests.Surface
import Cleap.Tests.Q16
import Cleap.Tests.Names
import Cleap.Tests.Shapes
import Cleap.Tests.RegressTypes
import Cleap.Tests.RegressFuns
import Cleap.Tests.RegressCore
import Cleap.Tests.Review
import Cleap.Tests.Boundaries
import Cleap.Tests.Admissible
import Cleap.Tests.Connect
import Cleap.Tests.Constraints
import Cleap.Tests.Evidence
import Cleap.Tests.Correspondence
import Cleap.Tests.Milestone
import Cleap.Tests.SearchDiff
import Cleap.Tests.Rigid
import Cleap.Tests.Witness
import Cleap.Tests.Combinations

/-!
# The audit of every generated declaration (TASK-3y, TASK-3i J7, TASK-A1)

Imports every test module that generates declarations, and runs the three checks of
`Cleap.Meta.Audit` on all of them (D29, TASK-A1 V1): structural; no axiom in generated
definitions, up to the callees of their tier 2 calls; and the transitive dependency report,
whose profiles are counted. The counts are pinned, so that a generator that stops recording its
output, or a new dependency, is noticed.

The profiles of the headline theorems are pinned below (TASK-A1, A1.2). They are computed, with
the roots through which a theorem needs `Classical.choice`; `lake exe audit` (rule R9) checks
every theorem against the exception list.
-/

/--
info: audit: 509 generated declarations, structural, axiom-free computation, profiles: 508 none, 1 propext + Quot.sound; 289 generated proofs, structural, profiles: 201 none, 78 propext + Quot.sound, 10 propext + Quot.sound + Classical.choice
-/
#guard_msgs in
#audit_generated

/-! ## Headline profiles (TASK-A1, A1.2) -/

/--
info: KicsLean.theoremE: propext + Quot.sound + Classical.choice; choice roots [KicsLean.bfs_eq]
---
info: KicsLean.Refining.search_complete: propext + Quot.sound + Classical.choice; choice roots [KicsLean.bfs_eq, KicsLean.rounds_sorted, KicsLean.sameAs_refl, KicsLean.Refining.search_complete]
---
info: KicsLean.DecisionMap.mergeSpec: propext + Quot.sound + Classical.choice; choice roots [KicsLean.DecisionMap.aliasSpec, KicsLean.DecisionMap.nodup_length_le, KicsLean.DecisionMap.wellScoped_add_alias]
-/
#guard_msgs in
#axiom_profile KicsLean.theoremE KicsLean.Refining.search_complete KicsLean.DecisionMap.mergeSpec

/--
info: Cleap.Tests.Milestone.answers_iff: propext + Quot.sound + Classical.choice; choice roots [KicsLean.addAliasF_same, KicsLean.addBind_same_holds, KicsLean.DecisionMap.aliasSpec, KicsLean.DecisionMap.model_spec, KicsLean.DecisionMap.nodup_length_le, KicsLean.DecisionMap.step_spec, KicsLean.DecisionMap.wellScoped_add_alias, KicsLean.Bool.L.narrow_sound, KicsLean.N.L.narrow_sound, KicsLean.N.L.simulate]
---
info: Cleap.Tests.Milestone.search_exact: propext + Quot.sound + Classical.choice; choice roots [KicsLean.addAliasF_same, KicsLean.addBind_same_holds, KicsLean.DecisionMap.aliasSpec, KicsLean.DecisionMap.model_spec, KicsLean.DecisionMap.nodup_length_le, KicsLean.DecisionMap.step_spec, KicsLean.DecisionMap.wellScoped_add_alias, KicsLean.Bool.L.narrow_sound, KicsLean.N.L.narrow_sound, KicsLean.N.L.simulate]
---
info: Cleap.Tests.Milestone.search_has_instance: propext + Quot.sound + Classical.choice; choice roots [KicsLean.addAliasF_same, KicsLean.addBind_same_holds, KicsLean.DecisionMap.aliasSpec, KicsLean.DecisionMap.model_spec, KicsLean.DecisionMap.nodup_length_le, KicsLean.DecisionMap.step_spec, KicsLean.DecisionMap.wellScoped_add_alias, KicsLean.N.L.simulate]
---
info: Cleap.Tests.Correspondence.toRef_add: propext + Quot.sound
-/
#guard_msgs in
#axiom_profile Cleap.Tests.Milestone.answers_iff Cleap.Tests.Milestone.search_exact
  Cleap.Tests.Milestone.search_has_instance Cleap.Tests.Correspondence.toRef_add

/--
info: KicsLean.rigid1_embed: none
---
info: KicsLean.rigid1_mono: none
---
info: KicsLean.rigid1_good: none
---
info: KicsLean.rigid1_sound: none
---
info: KicsLean.rigid1_complete: none
---
info: KicsLean.rigid1_subset: none
-/
#guard_msgs in
#axiom_profile KicsLean.rigid1_embed KicsLean.rigid1_mono KicsLean.rigid1_good
  KicsLean.rigid1_sound KicsLean.rigid1_complete KicsLean.rigid1_subset
