import Cleap.Bridge.GraphGenPair
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixtures: an unknown bound behind a guard (step G17.2)

CR1 and CA1 of doc/CHECKS.md for a query that binds an unknown between two guards (`regB`): its source theorem, its
graph, and its coverage, whose proof has a route of its own. For each: an injected kernel failure after its work that
leaves nothing, with a retry, and what it emits against what it records.
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.E5Fixtures.BehindGuard

@[logic] def regB : N × N :=
  let p : N × N := free; atom!(p.1 ≤ 2) &> (let x : N := free; atom!(x ≤ p.1) &> (x, p.2))

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regB

/--
info: regB.sourceA: the answers of `Cleap.Bridge.E5Fixtures.BehindGuard.regB` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ 2) &> (let x := free; atom!(x ≤ p.1) &> (x, p.2))
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regB

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regB

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.BehindGuard.regB: no public input; private bindings: free p
observation: the result, of type N × N
regB.graph: the graph, the results the query admits
regB.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 2 ∧ ∃ x, x ≤ p₁ ∧ v = Source.Val.pair (Source.Val.ofNat x) (Source.Val.ofNat p₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections; step G9.1)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regB

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regB

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.BehindGuard.regB at `Cleap.Bridge.defaultSchedule`:
  regB.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regB.coversAtRead: the same, read through regB.graph_iff
  the closed coverage is `Cleap.Bridge.E5Fixtures.BehindGuard.regB.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.BehindGuard.regB.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regB

end Cleap.Bridge.E5Fixtures.BehindGuard
