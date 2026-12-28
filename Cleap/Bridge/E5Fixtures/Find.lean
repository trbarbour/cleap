import Cleap.Bridge.M13Client
import Cleap.Bridge.M9Client
import Cleap.Bridge.NegFind
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_neg_find` (step LU4)

CR1 and CA1 of doc/CHECKS.md for the command of `Cleap.Bridge.NegFind`: an injected kernel failure after its work leaves nothing, and the command itself declares and records nothing, whether it
answers directly or asks the table.
-/

namespace Cleap.Bridge.E5Fixtures.Find

open Cleap.Bridge.NegTable Cleap.Bridge.M13Client

/--
info: rollback: command `Cleap.Bridge.NegFind.elabLogicNegFind`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegFind.elabLogicNegFind in
#logic_neg_find round3.replyAny (Request.any round3.input) run3

/--
info: no result at this input, since these can't hold together:
  guard 1: a + b + 9 ≤ c
  guard 2: c + 9 ≤ d
  guard 3: d ≤ a + b
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: registration: command `Cleap.Bridge.NegFind.elabLogicNegFind`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegFind.elabLogicNegFind in
#logic_neg_find round3.replyAny (Request.any round3.input) run3

/--
info: asked the query's table, as `#logic_neg_show` does, since the request asks for every rule that applies:
unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
---
info: registration: command `Cleap.Bridge.NegFind.elabLogicNegFind`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegFind.elabLogicNegFind in
#logic_neg_find pinned.reply (Request.value pinned.input (.ofNat 1) (listAll := true)) runP

/-! **With a named input** (step M167A) it declares nothing either, and it leaves nothing after a failure. -/

/--
info: rollback: command `Cleap.Bridge.NegFind.elabLogicNegFind`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegFind.elabLogicNegFind in
#logic_neg_find (changing := h) M9Client.partBare.replyAny (Request.any (M9Client.partBare.input 5 1 1)) M9Client.runB

/--
info: no result at this input, since these can't hold together:
  guard 1: 5 ≤ a + b
  guard 2: a ≤ 1
  guard 3: b ≤ 1
h: exactly 3 more is enough (4)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: registration: command `Cleap.Bridge.NegFind.elabLogicNegFind`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegFind.elabLogicNegFind in
#logic_neg_find (changing := h) M9Client.partBare.replyAny (Request.any (M9Client.partBare.input 5 1 1)) M9Client.runB

end Cleap.Bridge.E5Fixtures.Find
