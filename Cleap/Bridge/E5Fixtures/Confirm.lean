import Cleap.Bridge.M13Client
import Cleap.Bridge.M19Confirm
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_neg_confirm` (step M19)

CR1 and CA1 of doc/CHECKS.md for the command of `Cleap.Bridge.M19Confirm`: an injected kernel failure after its work and one after its
theorem, each of which leaves nothing, with a retry; a refusal that leaves nothing; and what it emits against what it records. The theorem is
recorded. The lemma with the computation is one of Lean's auxiliaries of it.
-/

namespace Cleap.Bridge.E5Fixtures.Confirm

open Cleap.Bridge.NegTable Cleap.Bridge.M13Client

/-- info: rollback: command `Cleap.Bridge.M19Confirm.elabLogicNegConfirm`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.M19Confirm.elabLogicNegConfirm in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) as r1

/-- info: rollback: command `Cleap.Bridge.M19Confirm.elabLogicNegConfirm`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.M19Confirm.elabLogicNegConfirm at "decl" in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) as r2

/--
error: #logic_neg_confirm: this evidence is refused: it doesn't check for this request
Other evidence may exist
---
info: gained:
  declarations: none
  extension entries: none
-/
#guard_msgs in
#e8_gains in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) by (.rule (.inl (.freeN 4 [1, 1, 2]))) as r3

/--
info: #logic_neg_confirm Cleap.Bridge.M13Client.round3: Cleap.Bridge.M13Client.round3.r3: there is no result at this input
evidence: M19Cert.Evidence.rule (Sum.inl (AbsCases.CertX.freeN 4 [1, 1, 1]))
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
---
info: registration: command `Cleap.Bridge.M19Confirm.elabLogicNegConfirm`: recorded 1, types 0, source 0, auxiliaries 1, known 0, remainder 0
  recorded Cleap.Bridge.M13Client.round3.r3 (Cleap.Meta.generatedProofExt)
  auxiliary private _proof_<n> (tactic lemma of Cleap.Bridge.M13Client.round3.r3)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.M19Confirm.elabLogicNegConfirm in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) as r3

/--
error: #logic_neg_confirm: `Cleap.Bridge.M13Client.round3.r3` already exists; the generator does not overwrite or reuse it
---
info: gained:
  declarations: none
  extension entries: none
-/
#guard_msgs in
#e8_gains in
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) as r3

/--
info: #logic_neg_confirm Cleap.Bridge.M13Client.pinned: Cleap.Bridge.M13Client.pinned.r4: the value `Source.Val.ofNat
  1` is no result at this input
evidence: M19Cert.Evidence.sum [1, 1, 0, 2]
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
---
info: gained:
  declarations:
    _private.Cleap.Bridge.E5Fixtures.Confirm.0._proof_9
    Cleap.Bridge.M13Client.pinned.r4
  extension entries:
    Cleap.Meta.declOriginExt: +1
    Cleap.Meta.generatedProofExt: +1
-/
#guard_msgs in
#e8_gains in
#logic_neg_confirm (pinned.reply (Request.value pinned.input (.ofNat 1)) runP) as r4

end Cleap.Bridge.E5Fixtures.Confirm
