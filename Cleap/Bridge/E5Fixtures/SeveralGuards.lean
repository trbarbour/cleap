import Cleap.Bridge.GraphGenPair
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixtures: several guards, and a `match` behind one (step G16)

CR1 and CA1 of doc/CHECKS.md for the paths step G16 opened in existing commands: the source theorem and the graph
requests of a query with two guards and an opening between them, on a pair that it also reads by a second name. An
injected kernel failure after each command's work leaves nothing, with a retry, and what it emits is what it records.
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.E5Fixtures.SeveralGuards

@[logic] def regG : N × N :=
  let p : N × N := free; let q := p
  atom!(p.1 ≤ q.2) &> match p with | (x, y) => atom!(1 ≤ x) &> (y, x)

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regG

/--
info: regG.sourceA: the answers of `Cleap.Bridge.E5Fixtures.SeveralGuards.regG` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let q := p; atom!(p.1 ≤ q.2) &> (match p with | (x, y) => atom!(1 ≤ x) &> (y, x))
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regG

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regG

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.SeveralGuards.regG: no public input; private bindings: free p; deterministic q
observation: the result, of type N × N
regG.graph: the graph, the results the query admits
regG.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ 1 ≤ p₁ ∧ v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regG

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regG

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.SeveralGuards.regG:
  regG.soundAt: every result the search represents is in the graph; it holds at every schedule
  regG.soundAtRead: the same, read through regG.graph_iff
  the closed soundness is `Cleap.Bridge.E5Fixtures.SeveralGuards.regG.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regG

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regG

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.SeveralGuards.regG at `Cleap.Bridge.defaultSchedule`:
  regG.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regG.coversAtRead: the same, read through regG.graph_iff
  the closed coverage is `Cleap.Bridge.E5Fixtures.SeveralGuards.regG.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.SeveralGuards.regG.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regG

end Cleap.Bridge.E5Fixtures.SeveralGuards
