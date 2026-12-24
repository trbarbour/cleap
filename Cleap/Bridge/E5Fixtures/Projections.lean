import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.G17Proj
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixtures: projections as values (step G17.1)

CR1 and CA1 of doc/CHECKS.md for a query whose result is built from projections (`regV`): its source theorem and its
graph. For each: an injected kernel failure after its work that leaves nothing, with a retry, and what it emits against
what it records.
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.E5Fixtures.Projections

@[logic] def regV : N × N := let p : N × N := free; atom!(p.1 ≤ p.2) &> (p.2, p.1)

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regV

/--
info: regV.sourceA: the answers of `Cleap.Bridge.E5Fixtures.Projections.regV` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ p.2) &> (p.2, p.1)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regV

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regV

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.Projections.regV: no public input; private bindings: free p
observation: the result, of type N × N
regV.graph: the graph, the results the query admits
regV.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.Projections.regV.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regV

end Cleap.Bridge.E5Fixtures.Projections
