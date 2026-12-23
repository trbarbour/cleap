import Cleap.Bridge.GraphDecide
import Cleap.Bridge.GraphTele
import Cleap.Bridge.OpenPaired
import Audit.Registration
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: the emissions of step G14

CR1 and CA1 of doc/CHECKS.md for what step G14 adds: `#logic_derive_claims`, `#logic_graph_sound` and
`#logic_graph_covers` emit the evidence of a query without a supply (G14.2); `#logic_pair_source` emits the source
theorem of a pair of numerals, with and without a guard (G14.1). For each: what it emits against what it records,
and an injected kernel failure after its work that leaves nothing, with a retry. The injected failure of one
evidence family alone leaves the others.
-/

open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E5Fixtures.NoSupply

set_option guard_msgs.diff false

@[logic] def regP : N × N := let y : N := N.succ N.zero; (y, N.succ y)

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regP

/--
info: regP.source: the answers of `Cleap.Bridge.E5Fixtures.NoSupply.regP` are exactly the observations of its source term, registered as `source`:
  let y := 1; (y, y + 1)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.source (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regP

@[logic] def regA : N × N := let y : N := N.succ N.zero; atom!(y ≤ 3) &> (y, y)

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regA

/--
info: regA.sourceA: the answers of `Cleap.Bridge.E5Fixtures.NoSupply.regA` are exactly the observations of its source term (joint reading), registered as `source`:
  let y := 1; atom!(y ≤ 3) &> (y, y)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regA.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regA.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source regA

/--
info: rollback: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 7 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims regP

-- Goodness is a unit of its own: its failure leaves the bundle and the key consistency, and the claims that need
-- it are missing with that reason.
/--
info: #logic_derive_claims Cleap.Bridge.E5Fixtures.NoSupply.regP (from its source theorem regP.sourceA):
  certified: missing (the query has no generated goodness and typing)
  sound: missing (needs certified)
  covered: missing (the query's generated discovery evidence is missing)
  correct: missing (needs certified, sound and covered)
---
info: gained:
  declarations:
    Cleap.Bridge.E5Fixtures.NoSupply.regP.R
    Cleap.Bridge.E5Fixtures.NoSupply.regP.keyCons
  extension entries:
    Cleap.Meta.declOriginExt: +2
    Cleap.Meta.generatedProofExt: +2
-/
#guard_msgs in
#e8_dry
#e8_gains in
set_option cleap.test.injectFailureAt "Cleap.Bridge.E5Fixtures.NoSupply.regP.good" in
#logic_derive_claims regP
#e8_dry_end

/--
info: #logic_derive_claims Cleap.Bridge.E5Fixtures.NoSupply.regP (from its source theorem regP.sourceA):
  certified: regP.certified
  sound: regP.sound
  covered: regP.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: regP.correct
---
info: registration: command `Cleap.Meta.PairGen.elabLogicDeriveClaims`: recorded 7, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.R (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.certified (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.correct (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.covered (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.keyCons (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regP.sound (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairGen.elabLogicDeriveClaims in
#logic_derive_claims regP

@[logic] def regN : N := N.succ N.zero

#guard_msgs (drop info) in
#logic_pairing regN
#guard_msgs (drop info) in
#logic_graph regN

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 7 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regN

/--
info: #logic_graph_sound Cleap.Bridge.E5Fixtures.NoSupply.regN:
  regN.soundAt: every result the search represents is in the graph; it holds at every schedule
  regN.soundAtRead: the same, read through regN.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSound`: recorded 7, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.R (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.keyCons (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.sndAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regN.soundAtRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSound in
#logic_graph_sound regN

@[logic] def regC : N := N.succ (N.succ N.zero)

#guard_msgs (drop info) in
#logic_pairing regC
#guard_msgs (drop info) in
#logic_graph regC

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 7 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regC

/--
info: #logic_graph_covers Cleap.Bridge.E5Fixtures.NoSupply.regC at `Cleap.Bridge.defaultSchedule`:
  regC.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  regC.coversAtRead: the same, read through regC.graph_iff
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: recorded 7, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.R (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.cmpAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.good (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.graphCovers (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.NoSupply.regC.keyCons (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers in
#logic_graph_covers regC

end Cleap.Bridge.E5Fixtures.NoSupply
