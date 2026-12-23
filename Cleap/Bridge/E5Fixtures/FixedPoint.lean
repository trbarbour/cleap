import Cleap.Bridge.GraphDecide
import Cleap.Bridge.GraphTele
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: the emissions of step G13

CR1 and CA1 of doc/CHECKS.md for what step G13 adds to three commands: `#logic_derive_claims` derives a joint
source theorem from a binding one (G13.1); `#logic_graph_decide` emits a point through the numbers its fields
fix (G13.2); `#logic_graph` emits the graph of a choice after a `free` binding (G13.3). For each: what it
emits against what it records, and an injected kernel failure after its work that leaves nothing, with a retry.
-/

open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E5Fixtures.FixedPoint

set_option guard_msgs.diff false

@[logic] def regS : N × N := let y : N := free; (y, y)

#logic_pair_source regS

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 5 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims regS

-- The joint form is a unit of its own: its failure leaves the certification, and the report says why the
-- registered theorem is not used.
/--
info: #logic_derive_claims Cleap.Bridge.E5Fixtures.FixedPoint.regS:
  certified: regS.certified
  sound: missing (the joint form of the source theorem regS.source was not emitted)
  covered: missing (no completeness half)
  correct: missing (needs certified, sound and covered)
---
info: gained:
  declarations:
    Cleap.Bridge.E5Fixtures.FixedPoint.regS.certified
  extension entries:
    Cleap.Meta.capabilityExt: +1
    Cleap.Meta.claimExt: +1
    Cleap.Meta.declOriginExt: +1
    Cleap.Meta.generatedProofExt: +1
    Cleap.Meta.regOriginExt: +1
    Cleap.Meta.registrationExt: +1
-/
#guard_msgs in
#e8_dry
#e8_gains in
set_option cleap.test.injectFailureAt "Cleap.Bridge.E5Fixtures.FixedPoint.regS.sourceA" in
#logic_derive_claims regS
#e8_dry_end

/--
info: #logic_derive_claims Cleap.Bridge.E5Fixtures.FixedPoint.regS (from its source theorem regS.sourceA):
  certified: regS.certified
  sound: regS.sound
  covered: regS.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: regS.correct
---
info: registration: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: recorded 5, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regS.certified (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regS.correct (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regS.covered (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regS.sound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regS.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims regS

@[logic] def regG : N := let y : N := free; (atom!(y ≤ 1) &> y) <|> N.succ (N.succ (N.succ y))

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 10 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regG

/--
info: #logic_graph Cleap.Bridge.E5Fixtures.FixedPoint.regG: no public input; private bindings: free y
observation: the result, of type N
regG.graph: the graph, the results the query admits
regG.graph_iff: the result v is in the graph exactly when ∃ y, y ≤ 1 ∧ v = Source.Val.ofNat y ∨ v = Source.Val.ofNat (y + 3) (nested existentials in binding order, one per private binder: y; step G9.1)
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: recorded 10, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.T (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.graph (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.pubs (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.pubsNodup (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.pubsTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.sel (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.toRef_eq (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regG

/--
info: rollback: command `Cleap.Bridge.GraphDecide.elabLogicGraphDecide`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphDecide.elabLogicGraphDecide in
#logic_graph_decide regG [] (.ofNat 2) as r2

/--
info: #logic_graph_decide Cleap.Bridge.E5Fixtures.FixedPoint.regG: Cleap.Bridge.E5Fixtures.FixedPoint.regG.r3: the result is not in the graph: 2 alternatives, and each fails:
  the condition `y ≤ 1` fails at y = 2 (from the result)
  the result is 2, and no number `y` gives it as `y + 3`
---
info: registration: command `Cleap.Bridge.GraphDecide.elabLogicGraphDecide`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.r3 (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphDecide.elabLogicGraphDecide in
#logic_graph_decide regG [] (.ofNat 2) as r3

/--
info: #logic_graph_decide Cleap.Bridge.E5Fixtures.FixedPoint.regG: Cleap.Bridge.E5Fixtures.FixedPoint.regG.r4: the result is in the graph, with y = 1 (from the result)
---
info: registration: command `Cleap.Bridge.GraphDecide.elabLogicGraphDecide`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.FixedPoint.regG.r4 (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphDecide.elabLogicGraphDecide in
#logic_graph_decide regG [] (.ofNat 4) as r4

end Cleap.Bridge.E5Fixtures.FixedPoint
