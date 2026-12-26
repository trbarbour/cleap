import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M33First
import Cleap.Bridge.M48Tests

/-!
# Cleap.Bridge.M48ConfirmTests: `#logic_neg_confirm` with a supplied derivation (step M48, adopted)

doc/REVIEW-LEAN-AFTER-726.md; doc/reports/REPORT-M48.md, section 9. A derivation may use exact integer bound tightening (doc/DECISION-M48.md), which no certificate of the tables can. **The command takes it
under the table's present entries**: `guardsClash` for evidence about the guards, `valueClash` for evidence with the equation of the requested value. Lines, rows and
unknowns are counted from 0.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M13Client Cleap.Bridge.M15Client Cleap.Bridge.M38Client Cleap.Bridge.M23Client Cleap.Bridge.M23Round
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M38Tests (D669 D0)

namespace Cleap.Bridge.M48ConfirmTests

def runOdd : RunReport oddRest.ctx oddRest.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
/-- `D` with another line `i`. -/
def set (D : Derivation) (i : Nat) (l : Line) : Derivation := { D with lines := D.lines.set i l }

/-! ## Both scopes -/

/- No result at all, from the guards. The table's own search is undecided here (`M38Tests.tight_replies`). -/
/--
info: #logic_neg_confirm Cleap.Bridge.M38Client.tight: Cleap.Bridge.M38Client.tight.none: there is no result at this input
evidence: Evidence.guards D669
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards D669) as none
/- One value, with its equation. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M23Client.oddRest: Cleap.Bridge.M23Client.oddRest.not0: the value `Source.Val.ofNat
  0` is no result at this input
evidence: Evidence.value D0
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (oddRest.reply (Request.value oddRest.input (.ofNat 0)) runOdd) by (.value D0) as not0
/- One value, from the guards alone. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M38Client.tight: Cleap.Bridge.M38Client.tight.not5: the value `Source.Val.ofNat
  5` is no result at this input
evidence: Evidence.guards D669
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 5)) runT) by (.guards D669) as not5

/-- **What follows for a user**, on the original terms. -/
theorem uses : AbsRules.Excl (Inp.env tight.input) tight.negQuery.body ∧ ¬ Derives (Inp.env oddRest.input) oddRest.negQuery.body (.ofNat 0) :=
  ⟨tight.none.absent, oddRest.not0.excluded⟩

/-- info: tight.none : AbsentBy tight.negTable tight.input.env tight.negQuery.body (Evidence.guards D669) -/
#guard_msgs in
#check @tight.none
/--
info: oddRest.not0 : ExcludedBy oddRest.negTable oddRest.input.env oddRest.negQuery.body (Source.Val.ofNat 0)
  (Evidence.value D0)
-/
#guard_msgs in
#check @oddRest.not0

/- **Evidence with the equation says nothing about every value**: `oddRest` has the result 1. -/
/--
error: #logic_neg_confirm: this evidence is refused: it is about one value, and the request is about every value
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (oddRest.replyAny (Request.any oddRest.input) runOdd) by (.value D0) as r

/-! ## The value has to be total

Every term has the undefined value, and the check alone passes there (`M48Tests.undefined`). -/

/- So a request for it can't be made. -/
/--
error: Tactic `rfl` failed: The left-hand side
  isTotal Source.Val.bot
is not definitionally equal to the right-hand side
  true

⊢ isTotal Source.Val.bot = true
-/
#guard_msgs in
#logic_neg_confirm (tight.reply (Request.value tight.input .bot) runT) by (.guards D669) as r

/-- **And no evidence gives the theorem.** -/
theorem never_undefined (w : Evidence) : ¬ ExcludedBy tight.negTable (Inp.env tight.input) tight.negQuery.body .bot w := fun h => h.excluded .bot

/-! ## The table must have the entry -/

/-- `tight` with a table that has neither `guardsClash` nor `valueClash`. -/
@[logic] def bare : Cleap.Std.N :=
  let c : Cleap.Std.N := free; let b : Cleap.Std.N := free; let a : Cleap.Std.N := free
  atom!(2 ≤ c) &> atom!(a + a ≤ b + 3) &> atom!(a + c + c ≤ b + b + 3) &> atom!(a + b + b + 3 ≤ c + c) &> atom!(c ≤ a + a + b + b) &> a
#guard_msgs (drop info) in #logic_graph bare
#guard_msgs (drop info) in #logic_neg_table bare rules [guardAtom, letFree, freeN]
def runB : RunReport bare.ctx bare.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/- The evidence is right, and the table doesn't permit it. -/
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule guardsClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (bare.replyAny (Request.any bare.input) runB) by (.guards D669) as none

/-- The sum that excludes 1 from `pinned`, as a derivation. -/
def twice : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 1), (2, .row 3)], ([0, 0, 0, 0], 1)⟩], .line 0⟩

/- The same for a value. `pinnedOff` has `guardsClash` only. -/
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule valueClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (pinnedOff.reply (Request.value pinnedOff.input (.ofNat 1)) runO) by (.value twice) as not1

/-- **Each entry permits its own claim.** The evidence checks without the table, and with it the missing entry is named. -/
theorem entries :
    checkGuards (Inp.env bare.input) bare.negQuery.body D669 = none ∧
    refusalAny? bare.negTable (Inp.env bare.input) bare.negQuery.body (.guards D669) = some (.notEnabled (.inr .guardsClash)) ∧
    checkValue (Inp.env pinnedOff.input) pinnedOff.negQuery.body (.ofNat 1) twice = none ∧
    refusal? pinnedOff.negTable (Inp.env pinnedOff.input) pinnedOff.negQuery.body (.ofNat 1) (.value twice) = some (.notEnabled (.inr .valueClash)) ∧
    refusal? pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) (.value twice) = none := by decide +kernel

/- A request for the list of all rules stays refused. -/
/-- error: #logic_neg_confirm: the request asks for every rule that applies. One certificate doesn't show that a list is complete -/
#guard_msgs in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 5) (listAll := true)) runT) by (.guards D669) as r

/-! ## Evidence of another request -/

/- Another value. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [2, 2, 0] with the constant -5
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (oddRest.reply (Request.value oddRest.input (.ofNat 2)) runOdd) by (.value D0) as r
/- Another query. `loose` has results. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [0, -2, 2] with the constant -4
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (loose.replyAny (Request.any loose.input) runL) by (.guards D669) as r
/- Another public input. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [2, 2, 0] with the constant -8
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (restOf.reply (Request.value (restOf.input 8) (.ofNat 0)) runR) by (.value D0) as r

/-! ## Wrong evidence, with the first wrong line -/

/- A bound that isn't tightened the right way: `2c - 2b ≤ 3` says `c - b ≤ 1`, and the line says `c - b ≤ 0`. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 1 is the first that doesn't follow: what follows is another row: [0, -1, 1] with the constant -1
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards (set D669 1 ⟨.div 2 (.line 0), ([0, -1, 1], 0)⟩)) as r
/- Two wrong lines. The first is named. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 1 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 1
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards (set (set D669 1 ⟨.div 3 (.line 0), ([0, -1, 1], -1)⟩) 2 ⟨.div 0 (.line 1), ([0, 0, 0], 1)⟩)) as r
/- Right lines, and an end that can hold. -/
/--
error: #logic_neg_confirm: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 1 has the coefficient -1 there, so a large number satisfies the row
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (tight.replyAny (Request.any tight.input) runT) by (.guards { D669 with last := .line 1 }) as r

/-! ## Failure, refusal, retry and record -/

/-- info: rollback: command `Cleap.Bridge.M19Confirm.elabLogicNegConfirm`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.M19Confirm.elabLogicNegConfirm in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
/-- info: rollback: command `Cleap.Bridge.M19Confirm.elabLogicNegConfirm`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.M19Confirm.elabLogicNegConfirm at "decl" in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 2, -3] with the constant 5
Other evidence may exist
---
info: gained:
  declarations: none
  extension entries: none
-/
#guard_msgs in
#e8_gains in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D0) as again
/--
info: #logic_neg_confirm Cleap.Bridge.M38Client.tight: Cleap.Bridge.M38Client.tight.again: the value `Source.Val.ofNat
  7` is no result at this input
evidence: Evidence.guards D669
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
---
info: registration: command `Cleap.Bridge.M19Confirm.elabLogicNegConfirm`: recorded 1, types 0, source 0, auxiliaries 1, known 0, remainder 0
  recorded Cleap.Bridge.M38Client.tight.again (Cleap.Meta.generatedProofExt)
  auxiliary private _proof_<n> (tactic lemma of Cleap.Bridge.M38Client.tight.again)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.M19Confirm.elabLogicNegConfirm in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again
/--
error: #logic_neg_confirm: `Cleap.Bridge.M38Client.tight.again` already exists; the generator does not overwrite or reuse it
---
info: gained:
  declarations: none
  extension entries: none
-/
#guard_msgs in
#e8_gains in
#logic_neg_confirm (tight.reply (Request.value tight.input (.ofNat 7)) runT) by (.guards D669) as again

/-! ## Step M33's comparison takes it too -/

theorem against : ¬ M33First.Yes (Inp.env tight.input) tight.negQuery.body .any := M33First.Against.no (w := .cert (.guards D669)) (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M38Client.tight.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tight.none
/-- info: 'Cleap.Bridge.M23Client.oddRest.not0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oddRest.not0
/-- info: 'Cleap.Bridge.M48ConfirmTests.uses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uses
/-- info: 'Cleap.Bridge.M48ConfirmTests.never_undefined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms never_undefined
/-- info: 'Cleap.Bridge.M48ConfirmTests.against' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms against

end Cleap.Bridge.M48ConfirmTests
