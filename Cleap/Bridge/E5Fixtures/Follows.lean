import Cleap.Bridge.REP2Follows
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_follows` (step REP2, test T5)

CR1 and CA1 of doc/CHECKS.md for the command of `Cleap.Bridge.REP2Follows`: an injected kernel failure after its work
that leaves nothing, with a retry; and what it emits against what it records.
-/

namespace Cleap.Bridge.E5Fixtures.Follows

open Cleap.Trace

@[logic] def regF : Bool × Bool := let x := (false <|> true); (x, x)

def regT : Tm [] (.pair .bit .bit) :=
  .letS (.choice 1 (.lit false) (.lit true)) (.pair (.var .here) (.var .here))

/--
info: rollback: command `Cleap.Bridge.REP2Follows.elabLogicFollows`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP2Follows.elabLogicFollows in
#logic_follows regF against regT as r1

/--
info: #logic_follows Cleap.Bridge.E5Fixtures.Follows.regF: Cleap.Bridge.E5Fixtures.Follows.regF.r2: at every level, `Cleap.Bridge.E5Fixtures.Follows.regF` follows the supplied term
  regT
Its choices are labelled [1]. The term and its labels are taken as given: that they are those of the written program is not checked
---
info: registration: command `Cleap.Bridge.REP2Follows.elabLogicFollows`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.Follows.regF.r2 (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.REP2Follows.elabLogicFollows in
#logic_follows regF against regT as r2

end Cleap.Bridge.E5Fixtures.Follows
