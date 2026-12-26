import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.M13Client
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M38Tests

/-! Step M48: `#logic_neg_confirm` with derivations as evidence, on the copy that `run.sh` changes with `extend.patch`. `separate.lean` makes the same requests. -/

open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M13Client Cleap.Bridge.M38Client Cleap.Bridge.M23Client Cleap.Bridge.M23Round
open Cleap.Bridge.M38Tests (D669 D0)

def runOdd : RunReport oddRest.ctx oddRest.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def set (D : Derivation) (i : Nat) (l : Line) : Derivation := { D with lines := D.lines.set i l }
/-- `tight` with a table that has neither `guardsClash` nor `valueClash`. -/
@[logic] def bare : Cleap.Std.N :=
  let c : Cleap.Std.N := free; let b : Cleap.Std.N := free; let a : Cleap.Std.N := free
  atom!(2 ≤ c) &> atom!(a + a ≤ b + 3) &> atom!(a + c + c ≤ b + b + 3) &> atom!(a + b + b + 3 ≤ c + c) &> atom!(c ≤ a + a + b + b) &> a
#guard_msgs (drop info) in #logic_graph bare
#guard_msgs (drop info) in #logic_neg_table bare rules [guardAtom, letFree, freeN]
def runB : RunReport bare.ctx bare.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## Both scopes -/
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards D669) as none
#logic_neg_confirm (oddRest.reply (Request.value oddRest.input (.ofNat 0)) runOdd) by (.value D0) as not0
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 5)) runT) by (.guards D669) as not5
/-! ## For every value, with evidence about one -/
#logic_neg_confirm (oddRest.replyAny (Request.any oddRest.input) runOdd) by (.value D0) as r
/-! ## The undefined value -/
#logic_neg_confirm (tight.reply (Request.value tight.input .bot) runT) by (.guards D669) as r
/-! ## Borrowed: another value, another query, another public input -/
#logic_neg_confirm (oddRest.reply (Request.value oddRest.input (.ofNat 2)) runOdd) by (.value D0) as r
#logic_neg_confirm (loose.replyAny (Request.any loose.input) runL) by (.guards D669) as r
#logic_neg_confirm (restOf.reply (Request.value (restOf.input 8) (.ofNat 0)) runR) by (.value D0) as r
/-! ## A wrong line, two wrong lines, a wrong end -/
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards (set D669 1 ⟨.div 2 (.line 0), ([0, -1, 1], 0)⟩)) as r
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards (set (set D669 1 ⟨.div 3 (.line 0), ([0, -1, 1], -1)⟩) 2 ⟨.div 0 (.line 1), ([0, 0, 0], 1)⟩)) as r
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards { D669 with last := .line 1 }) as r
/-! ## A table without the rule, and a request for the list -/
#logic_neg_confirm (bare.replyAny (Request.any bare.input) runB) by (.guards D669) as none
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 5) (listAll := true)) runT) by (.guards D669) as r
/-! ## A certificate as before -/
#logic_neg_confirm (round3.replyAny (Request.any round3.input) run3) by (.rule (.inl (.freeN 4 [1, 1, 1]))) as old
/-! ## An injected failure, a refusal, and the retry -/
#e8_rollback command Cleap.Bridge.M19Confirm.elabLogicNegConfirm in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
#e8_rollback command Cleap.Bridge.M19Confirm.elabLogicNegConfirm at "decl" in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
#e8_gains in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D0) as again
#registration_check command Cleap.Bridge.M19Confirm.elabLogicNegConfirm in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
#e8_gains in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
/-! ## What is proved -/
#check @tight.none
#check @oddRest.not0
#print axioms tight.none
#print axioms oddRest.not0
