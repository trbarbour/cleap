import Cleap.Bridge.M177Client
import Cleap.Bridge.NegFind
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_neg_show (explaining)` (steps M184A and M191A)

CR1 and CA1 of doc/CHECKS.md for the elaborator of `Cleap.Bridge.M191Explain`: an injected kernel failure after its work leaves nothing, and the command itself declares and records nothing.
-/

namespace Cleap.Bridge.E5Fixtures.Explaining

open Cleap.Bridge.NegTable Cleap.Bridge.M177Client

/--
info: rollback: command `Cleap.Bridge.M191Explain.elabExplaining`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.M191Explain.elabExplaining in
#logic_neg_show (explaining) gap.reply (.value gap.input (.ofNat 3)) runG

/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 1, private numbers at least 3, 1); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 1 fails at a = 3 and x = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: none
how much is excluded: 3 is no result. This evidence says nothing about any other number
by guards 1 and 2 alone:
  guard 1: 5·x ≤ a
  guard 2: a ≤ 5·x + 1
in 4 cases:
  if a ≤ 2: none is 3 or more
  if a ≥ 3 and x = 0: no result, by guard 2
  if 3 ≤ a ≤ 4 and x ≥ 1: no result, by guard 1
  if a ≥ 5 and x ≥ 1: none is 3 or less
checked by the kernel on the query itself
---
info: registration: command `Cleap.Bridge.M191Explain.elabExplaining`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.M191Explain.elabExplaining in
#logic_neg_show (explaining) gap.reply (.value gap.input (.ofNat 3)) runG

end Cleap.Bridge.E5Fixtures.Explaining
