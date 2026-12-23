import Cleap.Bridge.GraphGenPair
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixtures: a matched pair, and an atom over numbers (steps G15.1, G15.2)

CR1 and CA1 of doc/CHECKS.md for the paths step G15 opened in existing commands: the source theorem and the
graph requests of a query that matches an unknown pair, with a guard (`regP`) and without (`regO`), and of one
whose atom reads no pair (`regA`). For each: an injected kernel failure after its work that leaves nothing, with
a retry, and what it emits against what it records.
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.E5Fixtures.OpenedPair

@[logic] def regP : N × N :=
  let p : N × N := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)
@[logic] def regO : N × N := let p : N × N := free; match p with | (x, y) => (y, x)
@[logic] def regA : N × N :=
  let x : N := free; let c : N := N.succ N.zero; atom!(x ≤ c) &> (c, x)

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regP

/--
info: regP.sourceA: the answers of `Cleap.Bridge.E5Fixtures.OpenedPair.regP` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regP

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regP

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.OpenedPair.regP: no public input; private bindings: free p
observation: the result, of type N × N
regP.graph: the graph, the results the query admits
regP.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ p₂ ∧ v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regP

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regP

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.OpenedPair.regP:
  regP.soundAt: every result the search represents is in the graph; it holds at every schedule
  regP.soundAtRead: the same, read through regP.graph_iff
  the closed soundness is `Cleap.Bridge.E5Fixtures.OpenedPair.regP.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regP

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regP

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.OpenedPair.regP at `Cleap.Bridge.defaultSchedule`:
  regP.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regP.coversAtRead: the same, read through regP.graph_iff
  the closed coverage is `Cleap.Bridge.E5Fixtures.OpenedPair.regP.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regP.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regP

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regO

/--
info: regO.source: the answers of `Cleap.Bridge.E5Fixtures.OpenedPair.regO` are exactly the observations of its source term, registered as `source`:
  let p := free; match p with | (x, y) => (y, x)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.source (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regO

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regO

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.OpenedPair.regO: no public input; private bindings: free p
observation: the result, of type N × N
regO.graph: the graph, the results the query admits
regO.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, v = Source.Val.pair (Source.Val.ofNat p₂) (Source.Val.ofNat p₁) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regO

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regO

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.OpenedPair.regO:
  regO.soundAt: every result the search represents is in the graph; it holds at every schedule
  regO.soundAtRead: the same, read through regO.graph_iff
  the closed soundness is `Cleap.Bridge.E5Fixtures.OpenedPair.regO.source` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regO

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regO

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.OpenedPair.regO at `Cleap.Bridge.defaultSchedule`:
  regO.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regO.coversAtRead: the same, read through regO.graph_iff
  the closed coverage is `Cleap.Bridge.E5Fixtures.OpenedPair.regO.source` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regO.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regO

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regA

/--
info: regA.sourceA: the answers of `Cleap.Bridge.E5Fixtures.OpenedPair.regA` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let c := 1; atom!(x ≤ c) &> (c, x)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regA

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regA

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.OpenedPair.regA: no public input; private bindings: free x; deterministic c
observation: the result, of type N × N
regA.graph: the graph, the results the query admits
regA.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat x) (the existential form: the private unknown is not the result, so it stays quantified)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.iface (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regA

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regA

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.OpenedPair.regA:
  regA.soundAt: every result the search represents is in the graph; it holds at every schedule
  regA.soundAtRead: the same, read through regA.graph_iff
  the closed soundness is `Cleap.Bridge.E5Fixtures.OpenedPair.regA.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regA

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regA

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.OpenedPair.regA at `Cleap.Bridge.defaultSchedule`:
  regA.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regA.coversAtRead: the same, read through regA.graph_iff
  the closed coverage is `Cleap.Bridge.E5Fixtures.OpenedPair.regA.sourceA` (a private binder: no closed claim from the graph)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 3, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.OpenedPair.regA.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regA

end Cleap.Bridge.E5Fixtures.OpenedPair
