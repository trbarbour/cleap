import Cleap.Bridge.GraphDecide
import Audit.Registration
import Cleap.Bridge.E8Rollback

/-!
# Registration fixtures: the closed and guardless requests (step G11.1, G11.2)

CR1 and CA1 of doc/CHECKS.md for the paths step G11 opened in existing commands: `#logic_pair_source`
without a guard (which emits `q.source` and `q.sourceA`), and `#logic_graph`, `#logic_graph_sound`,
`#logic_graph_covers` with no public binder, on the joint route (`regZ`) and the number route
(`regN`). For each: an injected kernel failure after its work that leaves nothing, with a retry, and
what it emits against what it records.
-/

open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E5Fixtures.ClosedGraph

@[logic] def regZ : N × N := let z : N := N.zero <|> N.succ N.zero; (z, z)
@[logic] def regN : N := let z : N := N.zero <|> N.succ N.zero; z

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regZ

/--
info: regZ.source: the answers of `Cleap.Bridge.E5Fixtures.ClosedGraph.regZ` are exactly the observations of its source term, registered as `source`:
  let z := 0 <|> 1; (z, z)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.source (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regZ

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regZ

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.ClosedGraph.regZ: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N × N
regZ.graph: the graph, the results the query admits
regZ.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ v = Source.Val.pair (Source.Val.ofNat z) (Source.Val.ofNat z) (nested existentials in binding order, one per private binder: z; step G9.1)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regZ

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regZ

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.ClosedGraph.regZ:
  regZ.soundAt: every result the search represents is in the graph; it holds at every schedule
  regZ.soundAtRead: the same, read through regZ.graph_iff
  the closed soundness is `Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.source` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regZ

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regZ

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.ClosedGraph.regZ at `Cleap.Bridge.defaultSchedule`:
  regZ.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regZ.coversAtRead: the same, read through regZ.graph_iff
  the closed coverage is `Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.source` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regZ.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regZ

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 10 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regN

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.ClosedGraph.regN: no public input; private unknowns: none; shared choices: z (step G10)
observation: the result, of type N
regN.graph: the graph, the results the query admits
regN.graph_iff: the result v is in the graph exactly when ∃ z, (z = 0 ∨ z = 1) ∧ v = Source.Val.ofNat z (nested existentials in binding order, one per private binder: z; step G9.1)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 10, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regN

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regN

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.ClosedGraph.regN:
  regN.soundAt: every result the search represents is in the graph; it holds at every schedule
  regN.soundAtRead: the same, read through regN.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.snd (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regN

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regN

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.ClosedGraph.regN at `Cleap.Bridge.defaultSchedule`:
  regN.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regN.coversAtRead: the same, read through regN.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.cmpAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.cmpF (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.ClosedGraph.regN.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regN

end Cleap.Bridge.E5Fixtures.ClosedGraph
