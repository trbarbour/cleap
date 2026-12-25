import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M23Tests
import Cleap.Bridge.M38Client

/-! Step M38: `#logic_neg_confirm` with derivations as evidence, in the copy that `run.sh` changes. The last three of the five are refused. -/

open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M38Client Cleap.Bridge.M23Client

/-- The run of `oddRest`. -/
def runOdd : RunReport oddRest.ctx oddRest.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- What step M30's finder has for `tight`. -/
def rounded (constant : Int) : M23Round.Derivation := ⟨[⟨.sum [(1, .row 2), (1, .unknown 0)], ([0, -2, 2], -3)⟩, ⟨.div 2 (.line 0), ([0, -1, 1], constant)⟩,
  ⟨.sum [(1, .unknown 0), (2, .line 1), (1, .row 3)], ([0, 0, 0], 1)⟩], .line 2⟩

#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards (rounded (-1))) as none
#logic_neg_confirm (oddRest.reply (Request.value oddRest.input (.ofNat 0)) runOdd) by (.value M23Tests.even) as not0
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards (rounded 0)) as wrong
#logic_neg_confirm (loose.replyAny (Request.any loose.input) runL) by (.guards (rounded (-1))) as none
#logic_neg_confirm (oddRest.replyAny (Request.any oddRest.input) runOdd) by (.value M23Tests.even) as none
#check @tight.none
#print axioms tight.none
#print axioms oddRest.not0
