import Cleap.Bridge.REP6Follows
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_follows_match` (step REP6, item 4)

CR1 and CA1 of doc/CHECKS.md for the command of `Cleap.Bridge.REP6Follows`, which adds a helper and then the theorem. A
kernel failure is injected after both, and between the two; each leaves nothing, and a retry under the same names adds
both. A refuted request, which has proved its helper by then, leaves nothing either.
-/

namespace Cleap.Bridge.E5Fixtures.FollowsMatch

open Cleap.Trace

@[logic] def regM : Bool := match (false, false) <|> (true, false) with | (_, b) => b

def regPairs : Tm [] (.pair .bit .bit) := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit false))

/--
info: rollback: command `Cleap.Bridge.REP6Follows.elabLogicFollowsMatch`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP6Follows.elabLogicFollowsMatch in
#logic_follows_match regM against (.snd regPairs) as r

/--
info: rollback: command `Cleap.Bridge.REP6Follows.elabLogicFollowsMatch`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP6Follows.elabLogicFollowsMatch at "decl" in
#logic_follows_match regM against (.snd regPairs) as r

/--
info: gained:
  declarations: none
  extension entries: none
-/
#guard_msgs (info, drop error) in
#e8_gains in
#logic_follows_match regM against (.fst regPairs) as r

/--
info: #logic_follows_match Cleap.Bridge.E5Fixtures.FollowsMatch.regM: Cleap.Bridge.E5Fixtures.FollowsMatch.regM.r: at every level, `Cleap.Bridge.E5Fixtures.FollowsMatch.regM` follows the supplied term
  regPairs.snd
`Cleap.Bridge.E5Fixtures.FollowsMatch.regM.M1.L` returns the second field at every level: `Cleap.Bridge.E5Fixtures.FollowsMatch.regM.r.reads`.
Its choices are labelled [1]. The term and its labels are taken as given: that they are those of the written program is not checked
---
info: registration: command `Cleap.Bridge.REP6Follows.elabLogicFollowsMatch`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.FollowsMatch.regM.r (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E5Fixtures.FollowsMatch.regM.r.reads (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.REP6Follows.elabLogicFollowsMatch in
#logic_follows_match regM against (.snd regPairs) as r

end Cleap.Bridge.E5Fixtures.FollowsMatch
