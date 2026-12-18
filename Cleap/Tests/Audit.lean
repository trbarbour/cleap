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
import Cleap.Tests.Precondition
import Cleap.Tests.RigidInstances
import Cleap.Tests.Grounding
import Cleap.Tests.Fairness
import Cleap.Tests.Cost
import Cleap.Tests.Solver
import Cleap.Tests.Exhibits
import Cleap.Tests.Constrained
import Cleap.Tests.Capability
import Cleap.Tests.ExactStore
import Cleap.Tests.Capsule
import Cleap.Tests.CapsuleCount
import Cleap.Tests.AtomSurface

/-!
# The audit of every generated declaration (TASK-3y, TASK-3i J7, TASK-A1)

Imports every test module that generates declarations. The three checks of `Cleap.Meta.Audit`
(D29, TASK-A1 V1: structural; no axiom in generated definitions, up to the callees of their tier 2
calls; and the transitive dependency report, whose profiles are counted) run on all of them, with
the source bridge's tests and the two fresh clients, once, in `Cleap.Bridge.AuditAll`, which
imports this module's imports (step E3, C7). The counts are pinned there, so that a generator that
stops recording its output, or a new dependency, is noticed. The cycle and count-gate audits
stay here.

The profiles of the headline theorems are pinned below (TASK-A1, A1.2). They are computed, with
the roots through which a theorem needs `Classical.choice`; `lake exe audit` (rule R9) checks
every theorem against the exception list.
-/

-- The audit of generated declarations over these modules, the source bridge's tests and the two
-- fresh clients runs once, in `Cleap.Bridge.AuditAll` (step E3, C7); here it was pinned at 1061
-- declarations and 2429 proofs.

-- Q1 of doc/TASK-B1.md: over every inductive group of the generated declarations, one memo
-- shared in either order gives each constant the axioms of a fresh walk.
/-- info: audit cycles: 370 constants in generated inductive groups; the shared memo equals fresh walks in both orders -/
#guard_msgs in
#audit_cycles

/-! The count gate (TASK-C2c, M4): every `KicsLean.CountGate` in the tested package is declared by
`count_gate` after the source check, except the one fixture that the audit must find. -/

/--
info: count gate audit: 5 gates declared by `count_gate`; made without it: [Cleap.Tests.CapsuleCount.bypassFixture, Cleap.Tests.CapsuleCount.consumeFixture, Cleap.Tests.CapsuleCount.transportFixture]
-/
#guard_msgs in
#count_gate_audit

/-! ## Headline profiles (TASK-A1, A1.2) -/

/--
info: KicsLean.theoremE: propext + Quot.sound
---
info: KicsLean.Refining.search_complete: propext + Quot.sound
---
info: KicsLean.DecisionMap.mergeSpec: propext + Quot.sound
-/
#guard_msgs in
#axiom_profile KicsLean.theoremE KicsLean.Refining.search_complete KicsLean.DecisionMap.mergeSpec

/--
info: Cleap.Tests.Milestone.answers_iff: propext + Quot.sound
---
info: Cleap.Tests.Milestone.search_exact: propext + Quot.sound
---
info: Cleap.Tests.Milestone.search_has_instance: propext + Quot.sound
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
